"""Construct reusable profiles and transfer maps for lengths 35 through 49."""
from pathlib import Path
from enumerate import common,fac
from bounds import read_profiles,moduli
from gen_profile import compress
import json,sys

def powers(n,limit):
    out=[1]
    for p,e in fac(n).items():
        old=out
        out=[x*p**j for j in range(e+1) for x in old if x*p**j<=limit]
    return out

def clipped(F,first):
    # Only high exponents are needed here, so enumerate complementary divisors.
    limit=F//(1<<max(0,first-1))
    return [F//x for x in sorted(powers(F,limit),reverse=True)]

def unpack(req):
    return {int(j):int(x) for j,x in req.items()}
def packed(pp):
    return hex(sum((x-1)<<(24*j)for j,x in pp.items()))
def grid(F,pp):
    return '⟨'+','.join(map(str,(F,max(pp),0,min(pp),max(pp),packed(pp))))+'⟩'

def ext_moduli(k,need):
    if k!=37:return [common(k)]
    Y=read_profiles('profile.out')
    ms=set(moduli(k))
    options={F for F in ms if all(j<len(Y[F])-1 and Y[F][j]>=x for j,x in need.items())}
    out=[]
    while ms:
        F=max(options,key=lambda F:(sum(q%F==0 for q in ms),-F))
        assert any(q%F==0 for q in ms)
        ms={q for q in ms if q%F}
        out.append(F)
    return out

def join(labels):
    if len(labels)==1:return labels[0]
    n=len(labels)//2
    return f'(join {join(labels[:n])} {join(labels[n:])})'

def write_ext(k,need):
    import time
    t=time.monotonic()
    grids=ext_moduli(k,need)
    header='''import SunProfileJoin

/-! Complementary high-level checks for the length %d profiles. -/

namespace SunProfile
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000
'''%k
    headname=f'SunExc{k}'
    good=[];files=[headname]
    cert=[]
    calls=[]
    for j,F in enumerate(grids):
        name=f'h{k}_{j}'
        D=clipped(F,min(need))
        W=1 if k==37 else 8 if k==41 else 7 if k==38 else 4
        while True:
            try:
                h,v,stat=compress(F,need,D,W)
                break
            except AssertionError as e:
                if e.args or W>=10:raise
                W+=1
        print(k,j,F//common(k),len(D),W,stat,flush=True)
        start=1<<W
        header+='\ndef '+name+' : Grid := ⟨'+','.join(map(str,h[:-1]))+','+hex(h[-1])+'⟩\n'
        calls.append((name,start,v))
        good.append((name,F,need))
    Path(headname+'.lean').write_text(header+'\nend SunProfile\n')
    parts=[];batch=[];cost=0
    for name,start,vs in calls:
        for i,code in enumerate(vs,start):
            if batch and cost+code.bit_length()>185000:
                parts.append(batch);batch=[];cost=0
            batch.append((name,i,code))
            cost+=code.bit_length()
    if batch:parts.append(batch)
    joins={name:[]for name,_,_ in calls}
    for j,part in enumerate(parts):
        modname=f'{headname}Part{j+1:02}'
        files.append(modname)
        out=f'''import {headname}

namespace SunProfile
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

'''
        terms={}
        for name,i,code in part:
            label=f'chk{name}_{i}'
            out+=f'private theorem {label} : tile {name} {i} {hex(code)} = true := by decide +kernel\n'
            terms.setdefault(name,[]).append((i,f'(one {label})'))
        for name,options in terms.items():
            label=f'arc{name}_{j}'
            joins[name].append(label)
            out+=f'\ntheorem {label} : Tiles {name} {options[0][0]} {options[-1][0]+1} :=\n  {join([x for i,x in options])}\n#print axioms {label}\n'
        Path(modname+'.lean').write_text(out+'\nend SunProfile\n')
    out='import SunProfileSound\n'+''.join('import '+f+'\n'for f in files[1:])+'\nnamespace SunProfile\n'
    for name,start,v in calls:
        out+=f'\ntheorem proof{name} : Denominators {name} :=\n  ofTiles (by decide +kernel) (by decide +kernel) {join(joins[name])}\n#print axioms proof{name}\n'
    modname=f'SunSupplement{k}'
    files.append(modname)
    Path(modname+'.lean').write_text(out+'\nend SunProfile\n')
    print(k,'files',len(files),'seconds',round(time.monotonic()-t,2),flush=True)
    return files,good

def run():
    cases=json.loads(Path('uppercases.json').read_text())
    files=[]
    for k in range(35,50):
        if str(k)not in cases:continue
        req,p,need=cases[str(k)]
        if need:
            mods,good=write_ext(k,unpack(need))
            files+=mods
    Path('extlist').write_text('\n'.join(files)+'\n')
if __name__=='__main__':run()
