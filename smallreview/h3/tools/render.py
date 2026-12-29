"""Reconstruct and check the length-12 witnesses, then regenerate the Lean data.
Run from an empty scratch directory with a text search result as argument.
Python 3.10 or later. The Lean build does not depend on these programs.
"""
from collections import Counter,defaultdict
from math import factorial,lcm,gcd
import sys
from pathlib import Path

def check(truth,message):
    if not truth:
        raise ValueError(message)

def setbits(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x-=bit

def present(mask,x):return x>=0 and bool(mask>>x&1)

class Fiber:
    def __init__(self,ids,C,B,b,target):
        self.ids=ids
        self.t=target
        # Test each increment literally, retaining the coefficient for traceback.
        menus={}
        for i in ids:
            menu=[a for a in range(target+1) if (B[i]+b*a)%B[i]==0 and C[i]%(B[i]+b*a)==0]
            menus[i]=menu
        order=sorted(ids,key=lambda i:-len(menus[i]))
        order=order[1::2]+order[::2][::-1]
        self.order=order
        self.menus=menus
        possible=[1]
        clip=(1<<(target+1))-1
        for i in reversed(order):
            u=0
            for a in menus[i]:u|=possible[-1]<<a
            possible.append(u&clip)
        possible.reverse()
        self.prefix=[{0:1}]
        for j,i in enumerate(order):
            keep=set(target-a for a in setbits(possible[j+1]))
            last=self.prefix[-1]
            curr={}
            if len(keep)<=len(last):
                for t in keep:
                    w=0
                    for a in menus[i]:
                        if a>t:break
                        prev=last.get(t-a)
                        if prev:w|=prev<<(i*a)
                    if w:curr[t]=w
            else:
                for t,w in last.items():
                    for a in menus[i]:
                        if t+a>target:break
                        if t+a in keep:curr[t+a]=curr.get(t+a,0)|(w<<(i*a))
            self.prefix.append(curr)
        self.final=self.prefix[-1][target]
    def trace(self,z):
        t=self.t
        check(present(self.final,z),'requested absent bit')
        coeff={}
        for j in reversed(range(len(self.order))):
            i=self.order[j]
            for a in self.menus[i]:
                if a>t:break
                if present(self.prefix[j].get(t-a,0),z-i*a):
                    coeff[i]=a;t-=a;z-=i*a
                    break
            else:raise ArithmeticError('traceback')
        check(t==0 and z==0,'bad traceback origin')
        return coeff

P,C=120,165000
T=P*C
A=18
M=T//A
inv=pow(7,-1,T)
Cap=[factorial(i)*factorial(11-i) for i in range(12)]
def build(path,trace=True):
    groups=defaultdict(lambda: defaultdict(list))
    words={}
    for l in Path(path).read_text().splitlines():
        s,r,q,m,B,W,t,h,n,*rest=map(int,l.split())
        X=rest[:n];Y=rest[n+1:]
        assert len(Y)==rest[n] and q==126 and C%s==0 and 0<=r<120
        assert len(Y)==len(set(Y))
        assert m.bit_count()==5
        lo=[i for i in range(12) if m>>i&1]
        hi=[i for i in range(12) if i not in lo]
        d=[(gcd(c,2**8) if (r+i)%8==0 else 1)*(gcd(c,3**4) if (r+i)%3==0 else 1)*(gcd(c,25) if (r+i)%5==0 else 1)*gcd(c,77) for i,c in enumerate(Cap)]
        b=[lcm(x,q) if i in hi else x for i,x in enumerate(d)]
        assert B==sum(b) and W==sum(i*x for i,x in enumerate(b)) and s==B+t+q*h
        pick=Fiber(lo,Cap,b,1,t) if trace else None
        for rev in [False,True]:
            a=((-r-11)%P if rev else r)
            outer=tuple(((11-i if rev else i),b[i]) for i in hi)
            outer=tuple(sorted(outer))
            key=(a,outer)
            bits=sum(1<<(11*h-y if rev else y) for y in Y)
            assert (key,h) not in words or words[(key,h)]==bits
            words[(key,h)]=bits
            for x in X:
                inc=pick.trace(x) if trace else {}
                L=tuple(sorted(((11-i if rev else i),v+b[i]) for i,v in inc.items()))
                w=(11*(B+t)-W-x if rev else W+x)
                if trace:
                    assert sum(v for i,v in L+outer)+q*h==s and sum(i*v for i,v in L+outer)==w
                pos=((s*a+w)*inv)%(P*s)
                groups[key][h].append((L,pos,s))
    return groups,words
def menu(key,slices):
    a,outer=key
    h=max(slices)
    menus={}
    for i,b in outer:
        menus[i]=[y for y in range(h+1) if (b+126*y)%b==0 and Cap[i]%(b+126*y)==0]
    return [(i,b,menus[i]) for i,b in sorted(outer,key=lambda u:(-len(menus[u[0]]),u[0]))]
def replay(groups,words,grids=True):
    cols=[0]*A;counts=Counter();unique=0
    worst=[];cost=0
    for key,slices in groups.items():
        slots=menu(key,slices)
        pitch=11*max(slices)+1
        nbits=pitch*(max(slices)+1)
        mask=(1<<nbits)-1
        total=sum(len(v) for i,b,v in slots)
        cost+=nbits*total
        worst.append((nbits*total,total,max(slices),key))
        if grids:
            word=1
            for i,b,options in reversed(slots):
                nextword=0
                for y in options:nextword|=word<<(y*(pitch+i))
                word=mask&nextword
        for h,Ls in slices.items():
            V=words[(key,h)]
            if grids:assert V & (word>>(h*pitch)) == V
            for L,pos,s in Ls:
                unique+=1
                for v in range(pos,T,s*P):
                    j,a=divmod(v,A)
                    cols[a]|=V<<j
                    counts[a]+=1
    for col in cols:assert ((col|(col>>M))+1)%2**M==0
    print('PASS',len(groups),'grids',len(words),'slices',unique,'low tuples',sum(counts.values()),'shifts',counts)
    print('Estimate total raw shifts',cost*0.125/(1<<30),'GiB')
    print('Largest nominal shift GB,menu count,h,r',[(round(n/8e9,3),count,h,key[0]) for n,count,h,key in sorted(worst,reverse=True)[:12]])
    worstkey=max(worst)[3]

    return worstkey
def gen_grid(num,key,gr,words):
    slices=gr[key]
    slots=['⟨0,[]⟩']*12
    for i,b,Y in menu(key,slices):
        slots[i]=f'⟨{b},{Y}⟩'
    ss=[f'⟨{h},{hex(words[(key,h)])}⟩' for h in slices]
    return f'def g{num} : Grid := ⟨{key[0]},{max(slices)},[{",".join(slots)}],[{",".join(ss)}]⟩\ntheorem ok{num} : g{num}.valid = true := by decide +kernel\n'
def begin(imports=['TwelveData']):
    return '\n'.join(f'import {name}' for name in imports)+'\n\nnamespace SunTwelve\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 4096\nset_option Elab.async false\n'
def gen_grids(gr,w):
    allkeys=list(gr)
    step=16
    for i in range(0,len(gr),step):
        p=Path(f'TGrid{i//step:02}.lean')
        s=begin()
        for j in range(i,min(i+step,len(gr))):
            s+=gen_grid(j,allkeys[j],gr,w)
        p.write_text(s+'\n#print axioms ok'+str(j)+'\nend SunTwelve\n')

def gen_positions(gr,w):
    refs=begin(['TwelveRows']+[f'TGrid{i//16:02}' for i in range(0,len(gr),16)])
    shifts=[defaultdict(list) for _ in range(A)]
    ident=0
    for n,(key,slices) in enumerate(gr.items()):
        for j,(h,Ls) in enumerate(slices.items()):
            ref=f'src{ident}'
            refs+=f'def {ref} : Source := ⟨g{n},{j},ok{n},by decide +kernel⟩\n'
            for L,pos,s in Ls:
                low=sum(c<<(18*j) for j,(i,c) in enumerate(L))
                assert all(c<262144 for i,c in L)
                for v in range(pos,T,s*P):
                    idx,a=divmod(v,A)
                    base=idx//32768*32768
                    shifts[a][base].append(f'⟨{ref},{low},{idx-base}⟩')
            ident+=1
    Path('TwelveCells.lean').write_text(refs+'\nend SunTwelve\n')
    for a,table in enumerate(shifts):
        ss=[f'⟨{b},[{",".join(table[b])}]⟩' for b in sorted(table)]
        body=begin(['TwelveCells'])+'set_option maxHeartbeats 12000000\n'
        for k,item in enumerate(ss):
            body+=f'private noncomputable def b{a}_{k} : Region := {item}\n'
        body+=f'noncomputable def marks{a} : List Region := ['+','.join(f'b{a}_{k}' for k in range(len(ss)))+']\n'
        body+=f'theorem checked{a} : check {a} marks{a} = true := by decide +kernel\n'
        body+=f'#print axioms checked{a}\nend SunTwelve\n'
        Path(f'TStrip{a:02}.lean').write_text(body)

def gen_all(gr,w):
    gen_grids(gr,w)
    gen_positions(gr,w)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    if len(sys.argv)!=2: raise ValueError('provide the text search output as argument')
    gr,w=build(sys.argv[1])
    replay(gr,w)
    gen_all(gr,w)
