"""Greedy cyclic subcovers with direct, untrusted Lean input."""
import argparse,json,hashlib,time
from math import prod
from pathlib import Path
from bisect import bisect_right

def row(data,i,x):
    X,_,a,b,factors=data[i-1]
    X=x or X
    pp=list(zip(factors[::2],factors[1::2]))
    F=prod(p**e for p,e in pp)
    B=F<<(b-a)
    U=(F+(1<<(a+1))-1)>>(a+1)
    V=1<<b
    # Iterate only partial products strictly below V. Distinct products
    # are positive divisors even if a factor occurs in more than one pair.
    ds=[1]
    for p,e in pp:
        old=ds;ds=[]
        for d in old:
            for _ in range(e+1):
                if d>=V:break
                ds.append(d)
                d*=p
    chosen=sorted(d<<(b+1-d.bit_length()) for d in ds if d>=1<<a)
    if not chosen:raise ArithmeticError('no mantissas')
    first=chosen[-1]//2
    z=[first]
    while (X+1)*z[-1]<X*(2*V):
        limit=(X+1)*z[-1]//X
        m=bisect_right(chosen,limit)
        if not m or chosen[m-1]<=z[-1]:raise ArithmeticError(('failed gap',i,z[-1],limit))
        z.append(chosen[m-1])
    if B>2*U*V or any(B%d for d in z):raise ArithmeticError('invalid data')
    return X,U,V,B,b+1,z,len(chosen)

def segmented(i,X,U,V,B,w,z,ps,count,group):
    lines=['import SunSegments','','/-!',
      f'# Cyclic row {i} with {len(z)} retained divisors',
      'Each short chain is checked by the kernel. The final theorem composes',
      'the exact endpoints of these chains to certify the whole interval.',
      '-/','','namespace SunCycle','set_option maxHeartbeats 8000000',
      'set_option maxRecDepth 8192','set_option Elab.async false','']
    refs=[]
    for j in range(0,len(ps),group):
        part=ps[j:j+group]
        p=z[j*count]
        q=z[min((j+len(part))*count,len(z)-1)]
        nm=f'chain{i}p{len(refs)}';refs.append(nm)
        lines.append(f'private def {nm}Data : List Pack := [')
        lines.append('  '+',\n  '.join(part)+']')
        lines.append(f'private theorem {nm} : Segment {X} {B} {p} {q} :=')
        lines.append(f'  checked (w := {w}) (xs := {nm}Data) (by decide +kernel) (by decide +kernel)')
        lines.append('')
    def combine(ts):
        if len(ts)==1:return ts[0]
        mid=len(ts)//2
        return '(Segment.trans '+combine(ts[:mid])+' '+combine(ts[mid:])+')'
    lines.extend([f'theorem row{i} : Base {X} {U} {V} {B} :=',
                  '  close '+combine(refs)+' (by decide +kernel)','',
                  f'#print axioms row{i}','end SunCycle',''])
    return '\n'.join(lines)

def make(data,i,precision,count,group):
    X,U,V,B,w,z,n=row(data,i,precision)
    ps=[]
    j=1
    while j<len(z):
        v=z[j:j+count]
        packed=sum(x<<(w*j) for j,x in enumerate(v))
        ps.append(f'({len(v)}, 0x{packed:x}, {v[-1]})')
        j+=count
    module=f'SunCycle{i:03d}'
    text=f"""import SunCycle

/-! Kernel input for cyclic row {i} of the Sun LCM divisor tests.
The {len(z)} retained divisors are checked individually by SunCycle.verify. -/

namespace SunCycle
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private def points{i} : List Pack := [
  """+',\n  '.join(ps)+f"""]

theorem row{i} : Base {X} {U} {V} {B} :=
  verify (w := {w}) (first := {z[0]}) (xs := points{i}) (by decide +kernel)

#print axioms row{i}
end SunCycle
"""
    if len(z)>10000:
        text=segmented(i,X,U,V,B,w,z,ps,count,group)
    p=Path(module+'.lean');p.write_text(text)
    print(module,'X',X,'U',U,'V',V,'B',B,'mantissas',n,'points',len(z),'chunks',len(ps),'bytes',p.stat().st_size,'CPU',round(time.process_time(),2),flush=True)

def main():
    args=argparse.ArgumentParser()
    args.add_argument('rows',type=int,nargs='+')
    args.add_argument('--width',type=int,default=128,help='divisors per chunk')
    args.add_argument('--group',type=int,default=12,help='chunks per separately proved segment')
    args.add_argument('--x',type=int,help='override precision for a single row')
    args.add_argument('--data',type=Path,default=Path('../../snapshot/research/sun-lcm/tail/nets.json'))
    a=args.parse_args()
    print('input sha256',hashlib.sha256(a.data.read_bytes()).hexdigest(),flush=True)
    if a.x and len(a.rows)!=1:args.error('one row required with override')
    d=json.loads(a.data.read_text())
    for r in a.rows:make(d,r,a.x,a.width,a.group)
if __name__=='__main__':main()
