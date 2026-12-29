"""Assemble exact dyadic-field Lean witnesses for the supplied level demands."""
import sys,json,math
from pathlib import Path
from time import monotonic
HOME=Path(__file__).resolve().parent
MID=HOME.parent/'midreview'
sys.path.insert(0,str(MID))
from gen_profile import make_divisors,compress
from gen_net import join
FACTORS=[[18,20,28,105,165],[3,5],[3,7],[6,9,28,231],[1],[1],[6,7,8,11],
         [2,11],[8,22,77,84],[11,21],[1],[7,13]]
W=[2,3,3,3,4,4,4,5,5,6,7,7]
LIMIT=224000
def grids(k):
    d=json.loads((HOME/'demands_init.json').read_text())[str(k)]
    pp={int(j):int(v) for j,v in d.items()}
    fac=math.factorial
    g=math.gcd(fac(k-1),fac(k)//math.lcm(*range(1,k//2+1)))
    fs=[g*r for r in FACTORS[k-23]]
    assert all(any(math.lcm(g,fac(i)*fac(k-1-i))%d==0 for d in fs) for i in range(k))
    assert 1<=min(pp.values())<=max(pp.values())<=(1<<24)
    return fs,pp
def export():
    a={}
    for k in range(23,35):
        fs,pp=grids(k)
        a[k]=[[F,min(pp),max(pp),[pp.get(j,1)for j in range(min(pp),max(pp)+1)]]for F in fs]
    (HOME/'fields.json').write_text(json.dumps(a,separators=(',',':'))+'\n')
def process(k):
    fs,pp=grids(k)
    listg=[];roots=[];components=[];imports=[]
    base=f'SunMatrix{k}'
    leafnames=[];rootlines=[]
    seed=['import SunProfileJoin','',f'/-! Dyadic targets for all positions at length {k}. -/','','namespace SunProfile','']
    for j,F in enumerate(fs):
        tm=monotonic()
        D=make_divisors(F)
        w=W[k-23]
        while True:
            try:h,codes,st=compress(F,pp,D,w)
            except AssertionError as e:
                if e.args:raise
                w+=1;continue
            if st['maxBits']<64000:break
            w+=1
        del D
        assert h[0]==F
        print('grid',k,j,'width',w,'stats',st,'time',round(monotonic()-tm,2),flush=True)
        key=f'matrix{k}_{j}'
        seed += [f'def {key} : Grid := ⟨{F},{h[1]},{h[2]},{h[3]},{h[4]},{hex(h[5])}⟩','']
        listg.append(key)
        labels=[]
        for i,code in enumerate(codes,1<<w):
            label=f'sector{k}_{j}_{i}'
            components.append((key,i,code,label))
            labels.append(f'(one {label})')
        roots.append((key,labels))
    seed+= [f'def fields{k} : List Grid := ['+', '.join(listg)+']','']
    if k!=23:seed += [f'#print axioms SunProfile.fields{k}']
    seed+= ['end SunProfile','']
    (HOME/(base+'.lean')).write_text('\n'.join(seed))
    def emit(name,content):
        (HOME/(name+'.lean')).write_text('\n'.join(content+['','end SunProfile','']))
    packages=[];batch=[];bits=0
    for elem in components:
        b=elem[2].bit_length()
        if bits+b>LIMIT:packages.append(batch);batch=[];bits=0
        batch.append(elem);bits+=b
    if batch:packages.append(batch)
    for pn,batch in enumerate(packages,1):
        part=f'SunSectors{k}P{pn:02}'
        content=[f'import {base}','','/-! Exact integer checks of divisor coverage. -/','',
                 'namespace SunProfile','set_option maxHeartbeats 120000000','set_option maxRecDepth 16000','']
        for key,i,code,label in batch:
            content.append(f'theorem {label} : tile {key} {i} {hex(code)} = true := by decide +kernel')
        content+=['',f'#print axioms SunProfile.{batch[-1][3]}']
        emit(part,content)
        imports.append(part)
    content=['import SunRebase']+['import '+part for part in imports]+['',f'/-! All dyadic denominators for length {k}. -/','',
            'namespace SunProfile','set_option maxHeartbeats 5000000','set_option maxRecDepth 12000','']
    for key,labels in roots:
        content.extend([f'theorem den_{key} : Denominators {key} :=',
                         f'  ofTiles (by decide +kernel) (by decide +kernel) {join(labels)}',''])
    def cons(L):
        if not L:return 'nil'
        return f'(cons den_{L[0]} {cons(L[1:])})'
    content.extend([f'theorem cert{k} : Certified fields{k} := {cons(listg)}','',f'#print axioms SunProfile.cert{k}'])
    final=f'SunFields{k}'
    emit(final,content)
    (HOME/f'work{k}.list').write_text(' '.join([base]+imports+[final])+'\n')
if __name__=='__main__':
    export()
    for arg in sys.argv[1:]:process(int(arg))
