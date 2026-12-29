"""Generate sparse certificates for selected actual rows of the Sun data.

This is an untrusted proof generator. Lean rechecks the data independently.
Generated indices are one-based among the TSV data rows, excluding headers.
"""
from collections import defaultdict
from pathlib import Path
from math import prod
import argparse,sys,time
from sample import inputs,details,Fiber,blocks,setbits
from union import check

# A rectangle shares a quotient list among an arbitrary collection of
# low residues. All required quotients must support every residue in it.
def cut(X,Y,q,W):
    rest=(1<<q)-1
    allowed={}
    for h in range((X.bit_length()+q-1)//q):
        r=X>>(q*h)&rest
        if r and (Y<<h)&W:allowed[h]=r
    small=high=0
    rects=[]
    while rest:
        counts=[0]*q
        for r in allowed.values():
            for t in setbits(rest&r):counts[t]+=1
        t=min(setbits(rest),key=counts.__getitem__)
        takes=[h for h,r in allowed.items() if (r>>t)&1]
        new=rest;left=W;selected=[]
        while left:
            def score(h):
                y=Y<<h&left
                return (y.bit_count(),(new&allowed[h]).bit_count(),(high<<h&left).bit_count(),-h)
            h=max(takes,key=score)
            covered=Y<<h&left
            check(covered,'missing rectangle')
            left^=covered;new&=allowed[h];selected.append(h)
        check(new,'empty rectangle')
        for h in selected[::-1]:
            if len(selected)==1:break
            total=0
            for a in selected:
                if a!=h:total|=Y<<a
            if total&W==W:selected.remove(h)
        new=rest
        for h in selected:new&=allowed[h]
        residue=W
        for h in selected:residue&=~(high<<h)
        for h in selected:
            high|=(residue>>h)&Y
            residue&=~(high<<h)
            small|=new<<(q*h)
        check(new and not residue and not small&~X and not high&~Y,'unsupported rectangle')
        rects.append((new,selected))
        rest^=new
    return rects,small,high

def trace(F,w):
    check(w and w&F.final==w,'impossible traceback')
    needed={F.t:w}
    layers=[]
    for j in reversed(range(len(F.order))):
        i=F.order[j];before=F.prefix[j];menu=F.menus[i]
        parts=defaultdict(int)
        layer=[]
        for s,word in sorted(needed.items(),key=lambda sw:(-sw[1].bit_count(),sw[0])):
            avail={x:before[s-x]<<(i*x)&word for x in menu if s-x in before}
            avail={x:n for x,n in avail.items() if n}
            check(avail,'bad state')
            left=word
            choices=[]
            # If the same predecessor bits already suffice, they cost little.
            while left:
                def score(x):
                    match=avail[x]&left
                    free=match&(parts.get(s-x,0)<<(i*x))
                    return match.bit_count()+free.bit_count(),match.bit_count(),-x
                best=max(avail,key=score)
                useful=left&avail[best]
                check(useful,'failed trace')
                parts[s-best]|=useful>>(i*best)
                left^=useful
                choices.append(best)
            layer.append((s,word,choices))
        layers.append((i,sorted(layer)))
        needed=parts
    check(needed=={0:1},'new origin')
    return layers[::-1]

def content(k,n,top,limit):
    P,C,data=inputs(top,k)
    p,starts,q,Q,S,C,B,b,targets,l,m=details(k,P,data[n-1])
    groups=[[i for i in range(k) if a==(0 if l>>i&1 else 1 if m>>i&1 else 2)] for a in range(3)]
    A,D,F=[Fiber(ids,C,B,a,t) for ids,a,t in zip(groups,(1,q,Q),targets)]
    low=blocks(A.final,D.final,q) if m else A.final
    ratio=Q//q if m else Q
    output=blocks(low,F.final,ratio)
    check(output,'no complete output blocks')
    runs=[]
    while output:
        j=(output&-output).bit_length()-1
        a=output>>j
        length=(a^(a+1)).bit_length()-1
        runs.append((length,j))
        output-=((1<<length)-1)<<j
    length,j=max(runs,key=lambda lj:(lj[0],-lj[1]))
    start=j;stop=j+length
    if limit and limit<length:
        start+=(length-limit)//2
        stop=start+limit
    out=((1<<(stop-start))-1)<<start
    rectangles,small,high=cut(low,F.final,ratio,out)
    if m:
        inner,first,second=cut(A.final,D.final,q,small)
        parts=[(A,first,1),(D,second,q),(F,high,Q)]
        joins=[(inner,q,small),(rectangles,ratio,out)]
    else:
        parts=[(A,small,1),(F,high,Q)]
        joins=[(rectangles,ratio,out)]
    layers=[]
    for fiber,bits,b0 in parts:
        lines=trace(fiber,bits)
        fixed=[x for x in lines if len(fiber.menus[x[0]])==1]
        if fixed:
            # Move constant sites to the beginning, preserving active order.
            fixed=[(i,[(0,1,[0])]) for i,_ in fixed]
            lines=fixed+[(i,v) for i,v in lines if len(fiber.menus[i])>1]
        layers.append((fiber.t,bits,b0,lines))
    return (k,n,p,starts,S,B,layers,joins,start,stop,Q,length)

def number(z):
    if z<100000:return str(z)
    n=(z&-z).bit_length()-1
    if n>20:return f'(0x{z>>n:x} <<< {n})'
    return f'0x{z:x}'

def list_of(xs):return '['+', '.join(xs)+']'

def program(data,name):
    k,n,p,starts,S,B,parts,joins,start,stop,Q,length=data
    offset=sum(i*m for i,m in enumerate(B))
    L=offset+Q*start;H=offset+Q*stop
    script=['import SunTables','', '/-!',f'# A local certificate at length {k}, TSV row {n}.',
       f'Independent generated positive support for [{L},{H}) before the slope shift.',
       f'The raw row has modulus {p}, starts {starts} and slope {S}.',
       'This file certifies local moments only. It does not assert global coverage.',
       '-/','','open Finset SunLocal SunSupports','',f'namespace {name}','','set_option maxHeartbeats 8000000','set_option maxRecDepth 4096','',
       f'def d : Fin {k} → ℕ := !'+list_of(map(str,B)),'']
    clouds=[]
    for g,(t,bits,b0,layers) in enumerate(parts):
        prev=f'(startOK d {b0})'
        J='(∅ : Finset (Fin '+str(k)+'))'
        Sg=Zg=0
        for j,(i,layer) in enumerate(layers):
            suffix=f'{g}_{j}'
            group=f'G{suffix}'
            cell=f'c{suffix}'
            m=B[i]
            Sg+=m;Zg+=i*m
            line=list_of(f'({s},{number(w)},{list_of(map(str,ts))})' for s,w,ts in layer)
            script.append(f'def {group} : Finset (Fin {k}) := {J} ∪ {{{i}}}')
            script.append(f'def {cell} : Sparse := {line}')
            new=f'h{suffix}'
            script.extend([f'theorem {new} : Plane d {group} {Sg} {Zg} {b0} (state {cell}) := by',
                    f'  exact {prev}.sparse (i:={i}) (m:={m}) {cell} (by decide +kernel) (by decide +kernel)',''])
            prev=new;J=group
        script.extend([f'def bits{g} : ℕ := {number(bits)}',
                       f'theorem a{g} : Cloud d {J} {Sg+t*b0} {Zg} {b0} bits{g} := {prev} {t}',''])
        clouds.append((J,Sg+t*b0,Zg,b0,f'bits{g}'))
    J,s,z,b,x=clouds[0]
    script.append(f'theorem part0 : Full d {J} {s} {z} {b} {x} := a0.unit')
    for r,((rs,q,word),(K,u,v,c,y)) in enumerate(zip(joins,clouds[1:]),1):
        check(c==b*q,'scale mismatch')
        R=f'r{r}';W=f'w{r}'
        script.extend(['',f'def {R} : Rects := '+list_of(f'({number(A)},{list_of(map(str,hs))})' for A,hs in rs),
            f'def {W} : ℕ := {number(word)}',
            f'theorem merge{r} : Blocks {q} {x} {y} {W} :=',
            f'  blocksOfRects {R} (by decide +kernel) (by decide +kernel)'])
        J=f'({J} ∪ {K})'
        s+=u;z+=v;b=c;x=W
        script.extend([f'theorem part{r} : Full d {J} {s} {z} {b} {x} := by',
                    f'  exact part{r-1}.merge a{r} (by decide +kernel) (by decide +kernel) merge{r}'])
    check(s==S and z==offset,'bad join')
    script.extend(['',f'theorem supported : Span d {S} {L} {H} := by',
      f'  have h := part{len(joins)}',
      f'  have e : {J} = univ := by decide +kernel',
      '  rw [e] at h',
      f'  exact h.stripe (lo:={start}) (hi:={stop}) (by decide +kernel) (by decide +kernel)',
      '',f'end {name}','','#print axioms '+name+'.supported',''])
    return '\n'.join(script)
def run():
    a=argparse.ArgumentParser()
    a.add_argument('k',type=int)
    a.add_argument('row',type=int)
    a.add_argument('--top',type=Path,default=Path('../snapshot/research/sun-lcm'))
    a.add_argument('--limit',type=int,default=1,help='0 takes longest run in full')
    a.add_argument('--name',default='SunTrial')
    args=a.parse_args()
    data=content(args.k,args.row,args.top,args.limit)
    text=program(data,args.name)
    Path(args.name+'.lean').write_text(text)
    k,n,p,starts,S,B,parts,joins,start,stop,Q,length=data
    print('Length',k,'row',n,'Q',Q,'selected blocks',stop-start,'of',length,'moments',(stop-start)*Q)
    for t,bits,scale,layers in parts:
        cells=[x for _,cs in layers for x in cs]
        print('Scale',scale,'sum excess',t,'last bits',bits.bit_count(),'states',len(cells),'transitions',sum(len(x[2]) for x in cells))
    print('Rectangles',[len(r) for r,_,_ in joins],'source bytes',len(text.encode()),'CPU',round(time.process_time(),2))
if __name__=='__main__':run()
