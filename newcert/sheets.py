#!/usr/bin/env python3
"""Translate the finite schedules to Lean data. All arithmetic is rechecked in Lean.
Run from the package root. The output folder defaults to a new subdirectory.
"""
from pathlib import Path
import gzip, json, argparse, csv
from math import prod, factorial as fac, gcd, isqrt, lcm
from functools import cache
ROOT=Path(__file__).resolve().parents[1]
data=ROOT/'smallreview'/'cycle'/'PARAMETERS.tsv'
if not data.exists():data=ROOT/'smallreview'/'cycle_bundle'/'PARAMETERS.tsv'
with open(data) as src:
 rows={int(t['row']):tuple(int(t[x]) for x in 'XUVB') for t in csv.DictReader(src,delimiter='\t')}
assert sorted(rows)==[2,21,25,38,90,94,97]
source=ROOT/'largereview'/'seven'/'smallplans.json.gz'
if not source.exists():source=ROOT/'largereview'/'bundle'/'seven'/'smallplans.json.gz'
plans=json.loads(gzip.decompress(source.read_bytes()))

@cache
def rec(k):
 p=plans[str(k)]
 s=p['s']; g=p['g']; bs=p['radices']; T=prod(bs); S=p['star']
 M=fac(k-1); pi=sum(gcd(n,fac(min(n-1,64)))==1 for n in range(2,k))
 u=isqrt(M); w=(M&-M).bit_length()-1
 L=39*k//100; ell=k.bit_length()-1
 J=(k-pi-2*s-2*len(bs)-g+1)//2
 G=gcd(M,fac(k)//lcm(*range(1,k//2+1)))
 assert S%lcm(*range(1,32))==0 and S<=M
 h=k//2-1-2**(ell+1)//32
 assert S>=992*(k+3*T+max(fac(h)*fac(k-1-h),M//2**w)+pi*u)
 assert 0<s<=L-pi and 0<g and J>0
 assert len(bs)+pi+2*s<=k//2
 P=1
 for i,b in enumerate(bs):
    assert 2<=b<k
    assert G%(P*lcm(*range(1,2*b if i+1<len(bs) else b+1)))==0
    P*=b
 paths=[]
 D=[0]*s
 for path,d in zip(p['paths'],[1,2,4,8,16],strict=True):
    c=0; A=S//d
    for i,(row,f) in enumerate(path):
      c|=(2*sorted(rows).index(abs(row))+(row<0))<<(4*i)
      X,U,V,B=rows[abs(row)]
      assert G%(B<<(ell+1))==0 and i<s+J
      if row<0: U,V=V,2*U
      assert f==(2 if i>=s else (10 if i+1<s else (4*k+g-1)//g))
      assert 2*X<=(f-1)*A
      if i<s:
        D[i]=max(D[i],A*U)
        assert A>=32*V and 60*(f-1)<=X
      else:
        assert A>=16*V and 16*k<=X*(g+2*(i-s))
        assert A*U<=fac(k//2)*fac(k-1-k//2)
      A=f*A//X
    assert 2*k*A+2<=T
    paths.append((len(path),c))
 tax=prod(d//gcd(d,k) for d in range(1,L))
 for j,C in enumerate(D):
    assert C<=fac(L-1)*fac(k-L) or (M//C>=k and tax<=(M//C)**(L-pi-j))
 return f'⟨{ell},{g},{J},{bs[-1]},{S},{w},{u},{bs[:-1]},{D},{paths}⟩'

def make(a,b):
 assert a<=b
 decl=f'sheets{a}_{b}'
 name=f'exact{a}_{b}'
 terms=',\n  '.join(rec(k) for k in range(a,b+1))
 return f"""import SunKeep

/-! # Sun's two LCM questions at lengths {a} through {b}

This generated input is checked by proof reduction in the Lean kernel.
See newcert/sheets.py for the untrusted generator.
-/
namespace SunTail

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def {decl} : List Sheet := [
  {terms}]

theorem tested{a}_{b} : batch {a} {decl} = true := by decide +kernel

theorem blocks{a}_{b} : ∀ n : ℕ, {a} ≤ n → n < {b+1} → SunExact.BlockAt n :=
  batch_blocks tested{a}_{b}

theorem {name} : ∀ n : ℕ, {a} ≤ n → n < {b+1} → SunExact.ExactAt n :=
  batch_ok tested{a}_{b}
end SunTail
#print axioms SunTail.blocks{a}_{b}
#print axioms SunTail.{name}
"""
if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--output',type=Path,default=ROOT/'regenerated')
 parser.add_argument('--ranges',nargs='+',help='Specify inclusive endpoints, e.g. 50-59 60-69')
 args=parser.parse_args()
 if not __debug__:raise SystemExit('Please enable assertions.')
 args.output.mkdir(exist_ok=True,parents=True)
 for r in args.ranges or [p.stem.removeprefix('SunGroup').replace('_','-') for p in sorted((ROOT/'lean').glob('SunGroup*.lean'))]:
    a,b=map(int,r.split('-'))
    path=args.output/f'SunGroup{a}_{b}.lean'
    path.write_text(make(a,b))
    print(a,b,len(path.read_bytes()),'bytes')
