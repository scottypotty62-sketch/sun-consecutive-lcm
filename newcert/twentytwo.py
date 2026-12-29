"""Search for the scale partition at length 22."""
from math import prod,factorial as fac,gcd,isqrt
from functools import lru_cache
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
seq=[1,2,3,4,5,6,7,11,32,77,88,3872,8,9,10,13,14,15,16,17,18,30,33,128,132,192,484]
plans={22:(1<<38,{m:(0 if m<=11 else 1 if m<=18 else 2 if m<3872 else 4,) for m in seq})}
def v(n,p):
 e=0
 while n%p==0:e+=1;n//=p
 return e
def make(k):
 A,opts=plans[k];K=k-1;M=fac(K)
 P=tuple(i for i in range(2,k) if gcd(i,fac(i-1))==1)
 H=[]
 for p in P:
  h=p
  while h*p<=k:h*=p
  H.append(h)
 layers=[6 if p==2 else 4 if p==11 else 2 if p<=11 else 1 for p in P]
 pi=len(P)
 E=isqrt(M)+pi*(1<<((M.bit_length()+2)//3))+k+3320
 ps=[[p**v(fac(i)*fac(K-i),p) for p in P] for i in range(k)]
 def good(m,j,c,e):
    l=(90 if m<=4 else 96 if m<=11 else 61)
    f=13 if m==1 else 12 if m==2 else 11 if m<=4 else 10 if m<=11 else 17
    T=A*m;R=T-c-E
    return l*T<=100*R and 100*(e*T+m*(abs(2*j-K)*c+K*E))<=m*f*K*R
 def direct(i,lo,hi):
    c=1
    for a,p in enumerate(P):
      h=H[a]
      if hi[a] and (h%hi[a]==0 or (p*h%hi[a]==0 and abs(2*i-K)>h)): continue
      c*=ps[i][a]
    return good(1,i,c,1)
 @lru_cache(maxsize=None)
 def rescale(m,j0,lo,hi):
    far=max(j0,K-j0)
    L=[a//gcd(a,m) for a in lo]
    if opts[m][0]>max(0,sum(t>far for t in L)-1):return -1
    limits=m*K-1
    T=A*m
    for j in [j0]+[i for i in range(k) if i!=j0]:
      c=1
      for a,p in enumerate(P):
        h=H[a]
        if j==j0:
          if hi[a] and (m*h%hi[a]==0 or (m*p*h%hi[a]==0 and h<=far)): continue
        else:
          d=abs(j-j0)
          if d%L[a]!=0 or (hi[a] and (m*h)%hi[a]==0 and (m*d)%hi[a]==0):continue
        c*=ps[j][a]
      l=(90 if m<=4 else 96 if m<=11 else 61)
      f=13 if m==1 else 12 if m==2 else 11 if m<=4 else 10 if m<=11 else 17
      R=T-c-E
      if l*T>100*R:return -1
      limits=min(limits, m*(f*K*R-100*(abs(2*j-K)*c+K*E))//(100*T))
      if limits<1:return -1
    return limits
 scan=[(i,H[i]*P[i]**u) for i in range(pi) for u in range(layers[i])]
 def leaf(i,lo,hi):
    if direct(i,lo,hi):return 1,i
    z=prod(lo)
    for m in opts:
      if m==1 or z%m:continue
      near=(K*m+2*i-K+m)//(2*m)
      for j in [near,near-1,near+1]:
        if j<0 or j>K:continue
        e=1+abs(m*(2*j-K)+K-2*i)
        if e<=rescale(m,j,lo,hi):return m,j
    return None
 def grow(i,lo,hi,ss):
    a=leaf(i,lo,hi)
    if a:
      return a
    for idx,(w,e) in enumerate(ss):
      if hi[w] or e<=lo[w]: continue
      return (w,e,grow(i,lo,hi[:w]+(e,)+hi[w+1:],ss[idx+1:]),grow(i,lo[:w]+(e,)+lo[w+1:],hi,ss[idx+1:]))
    raise ValueError(('gap',i,lo,hi))
 tree=[]
 for i in range(k):
    order=scan
    tree.append(grow(i,(1,)*pi,(0,)*pi,order))
 return tree
def vals(k):
 P=tuple(i for i in range(2,k) if gcd(i,fac(i-1))==1)
 H=[]
 for p in P:
  a=1
  while p**(a+1)<=k:a+=1
  H.append(a)
 M=fac(k-1);A,opts=plans[k]; u=isqrt(M);v=1<<((M.bit_length()+2)//3);w=M.bit_length()
 pi=len(P)
 trees=make(k)
 used={1}
 def visit(t):
    if len(t)==2:
        used.add(t[0])
        return int(t[0]!=1)
    return visit(t[2])+visit(t[3])
 count=list(map(visit,trees))
 work=[(m,pi-opts[m][0]) for m in sorted(used)]
 def convert(t):
    if len(t)==2:
      m,j=t
      return '.keep' if m==1 else f'(.move {m} {j} {pi-opts[m][0]})'
    idx,e,no,yes=t
    p=P[idx];b=0
    while e%p==0:e//=p;b+=1
    assert e==1
    return f'(.test {p} {b} {convert(no)} {convert(yes)})'
 return f'⟨{A},{pi},{u},{v},{w},{list(zip(P,H))},{work}⟩',[convert(t) for t in trees],count

def generate(k):
 f,trees,counts=vals(k)
 names=[]
 head=f"""import SunJump22

/-! # Adaptive startup certificates at length {k}
Every scale has a fixed allowance for the number of occupied sites.
The ordinary layout certificates in Jobs are checked separately.
-/
namespace SunAdjust22
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family{k} : Family := {f}

theorem safe{k} : Safe {k} family{k} := by decide +kernel
end SunAdjust22
#print axioms SunAdjust22.safe{k}
"""
 name=f'SunFamily{k}'
 yield name,head
 a=0
 while a<k:
    b=a+1
    while b<k and sum(counts[a:b+1])<=95:b+=1
    val=',\n  '.join(trees[a:b])
    lab=f'{k}_{a}_{b}'
    body=f"""import {name}

/-! # Check the anchor positions from {a} to {b-1} at length {k} -/
namespace SunAdjust22
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules{lab} : List Tree := [
  {val}]

theorem checked{lab} : Covered {k} family{k} {a} {b} :=
  run_ok (ts := rules{lab}) (by decide +kernel)
end SunAdjust22
#print axioms SunAdjust22.checked{lab}
"""
    names.append(lab)
    yield 'SunBranch'+lab,body
    a=b
 proof='checked'+names[-1]
 for n in names[-2::-1]:proof='(combine checked'+n+' '+proof+')'
 intro=''.join(f'import SunBranch{n}\n' for n in names)
 yield 'SunAdaptive'+str(k),intro+f"""
/-! # All adaptive anchor positions at length {k} -/
namespace SunAdjust22
theorem adaptive{k} (schedules : Jobs {k} family{k}) : SunExact.BlockAt {k} :=
  adjusted safe{k} schedules {proof}
end SunAdjust22
#print axioms SunAdjust22.adaptive{k}
"""
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--output',type=Path,default=ROOT/'regenerated')
 opt=p.parse_args()
 opt.output.mkdir(exist_ok=True,parents=True)
 for k in [22]:
    for name,source in generate(k):
        (opt.output/(name+'.lean')).write_text(source)
        print(name,flush=True)
