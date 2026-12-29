from prune import *
def preamble(imports):
    return '\n'.join('import '+v for v in imports)+"""

namespace SunThirteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option Elab.async false
"""
def gridnum(n):return f'HGrid{n//32:02}'
def grids(gr,w,menus):
    out=defaultdict(list)
    for j,(key,slices) in enumerate(gr.items()):
        p,r,q,hi=key
        assert q%18==0 and q>0
        slots=['⟨0,[]⟩']*13
        for i,b,xs in menus[key]:
            slots[i]=f'⟨{b},{xs}⟩'
        lifts=[f'⟨{h},{hex(w[key,h])}⟩' for h in slices]
        term=f'⟨{p},{r},{q//18},{max(slices)},[{",".join(slots)}],[{",".join(lifts)}]⟩'
        out[gridnum(j)].append(f'noncomputable def g{j} : Grid := {term}\ntheorem ok{j} : g{j}.valid = true := by decide +kernel\n')
    for name,rows in out.items():
        Path(name+'.lean').write_text(preamble(['ThirteenData'])+'\n'.join(rows)+'\nend SunThirteen\n')

def cellnum(n):return f'HCell{n//32:02}'
def assemble(gr,w):
    items=defaultdict(list)
    batches=[defaultdict(lambda:defaultdict(list)) for _ in range(18)]
    k=0
    for j,(key,slices) in enumerate(gr.items()):
        p,r,q,hi=key
        for idx,(h,lows) in enumerate(slices.items()):
            ref=f'⟨g{j},{idx},ok{j},by decide +kernel⟩'
            if q==18:
                term=f'direct {ref} (by decide +kernel)'
            else:
                ww=pack(y*(q//18) for y in bits(w[key,h]))
                depth=w[key,h].bit_length().bit_length()
                term=f'⟨{ref},{hex(ww)},{depth},by decide +kernel⟩'
            items[j//32].append(f'noncomputable def cell{k} : Source := {term}\n')
            for L,pos,s in lows:
                assert p*s%18==0 and all(c<16777216 for _,c in L)
                packed=sum(c<<(24*v) for v,(_,c) in enumerate(L))
                z,a=divmod(pos,18)
                base=z//32768*32768
                batches[a][p*s//18][base].append(f'⟨cell{k},{packed},{z-base}⟩')
            k+=1
    for n,items0 in items.items():
        text=preamble(['ThirteenRows',gridnum(n*32)])+''.join(items0)+'\nend SunThirteen\n'
        Path(f'HCell{n:02}.lean').write_text(text)
    Path('ThirteenCells.lean').write_text(''.join(f'import HCell{n:02}\n' for n in items))
    for a,B in enumerate(batches):
        binds=preamble(['ThirteenCells'])
        bs=[]
        for u,(step,regions) in enumerate(B.items()):
            assert M%step==0
            regs=[]
            for j,(base,shifts) in enumerate(regions.items()):
                tag=f'loc{a}_{u}_{j}'
                binds+=f'private noncomputable def {tag} : Region := ⟨{base},[{",".join(shifts)}]⟩\n'
                regs.append(tag)
            bs.append(f'⟨{step},{M//step},[{",".join(regs)}]⟩')
        binds+=f'noncomputable def marks{a} : List Batch := [{",".join(bs)}]\n'
        binds+=f'theorem valid{a} : valid {a} marks{a} = true := by decide +kernel\n'
        binds+=f'#print axioms valid{a}\nend SunThirteen\n'
        Path(f'HMarks{a:02}.lean').write_text(binds)
        b=(-a)%18
        proof=preamble(list(dict.fromkeys([f'HMarks{a:02}',f'HMarks{b:02}'])))
        proof+=f'theorem checked{a} : check {a} marks{a} marks{b} = true := by decide +kernel\n'
        proof+=f'#print axioms checked{a}\nend SunThirteen\n'
        Path(f'HCheck{a:02}.lean').write_text(proof)

if __name__=='__main__':
    assert __debug__
    if len(sys.argv)!=2:
        raise SystemExit('supply the search output as argument')
    gr,w=read(sys.argv[1],True)
    shape(gr,w)
    menus=simplify(gr,w)
    grids(gr,w,menus)
    assemble(gr,w)
    print('PASS',len(gr),'grids',len(w),'slices',sum(len(l) for g in gr.values() for l in g.values()),'low tuples')
