"""Length-18 rational rescaling. Exhaustive branch tree from a fixed menu."""
from math import prod,factorial as fac,gcd,isqrt
from functools import lru_cache
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
A=24<<24
options=[tuple(row) for row in json.loads((ROOT/'newcert/opts18.json').read_text())]
assert json.loads((ROOT/'newcert/plan18.json').read_text())==[[j,A//d*m,m,P,l,q,D] for j,(m,d,P,l,q,D) in enumerate(options,1)]
assert all(A%d==0 and d in (1,2,3,4) for m,d,P,l,q,D in options)
def choice(i):
 return '⟨'+','.join(map(str,options[i-1]))+'⟩'
def v(n,p):
 e=0
 while n%p==0:e+=1;n//=p
 return e
def make(k):
 K=k-1;M=fac(K)
 P=tuple(i for i in range(2,k-1) if gcd(i,fac(i-1))==1)
 H=[]
 for p in P:
  h=p
  while h*p<=k:h*=p
  H.append(h)
 layers=[12 if p==2 else 4 if p==3 else 2 if p<=11 else 1 for p in P]
 pi=len(P)
 E=isqrt(M)+7*(1<<((M.bit_length()+2)//3))+k+6600
 ps=[[p**v(fac(i)*fac(K-i),p) for p in P] for i in range(k)]
 def good(m,j,c,e):
    l=options[0][3]
    f=100-options[0][4]
    T=A*m;R=T-c-E
    return l*T<=100*R and 100*(e*T+m*(abs(2*j-K)*c+K*E))<=m*f*K*R
 def direct(i,lo,hi):
    c=1
    for a,p in enumerate(P):
      h=H[a]
      if hi[a] and (h%hi[a]==0 or (p*h%hi[a]==0 and (abs(2*i-K)>h or (p==3 and 9<=i<=K-9)))): continue
      c*=ps[i][a]
    return good(1,i,c,2)
 @lru_cache(maxsize=180000)
 def rescale(o,j0,lo,hi):
    m,d,b,l,q,D=options[o-1]
    far=max(j0,K-j0)
    L=[(a*r)//gcd(a*r,m) for a,p in zip(lo,P) for r in [p**v(d,p)]]
    if pi-max(0,sum(t>far for t in L)-1)>b:return -1
    if D>prod(ps[j0][a] for a,t in enumerate(L) if t>far):return -1
    limits=m*K-1
    T=A//d*m
    for j in [j0]+[i for i in range(k) if i!=j0]:
      c=1
      for a,p in enumerate(P):
        h=H[a]
        u=hi[a]*(p**v(d,p))
        if j==j0:
          if u and (m*h%u==0 or (m*p*h%u==0 and h<=far)): continue
        else:
          dist=abs(j-j0)
          if dist%L[a]!=0 or (u and (m*h)%u==0 and (m*dist)%u==0):continue
        c*=ps[j][a]
      f=100-q
      R=T-c-E
      if l*(T-D)>100*R:return -1
      limits=min(limits, m*(f*K*R-100*(abs(2*j-K)*c+K*E))//(100*T))
      if limits<1:return -1
    return limits
 scan=[(i,H[i]*P[i]**u) for i in range(pi) for u in range(layers[i])]
 def leaf(i,lo,hi):
    if direct(i,lo,hi):return 0,i
    z=prod(lo)
    for o,(m,d,b,l,q,D) in enumerate(options,1):
      if z%m:continue
      near=(K*m+(2*i-K)*d+m)//(2*m)
      for j in [near,near-1,near+1,near-2,near+2,near-3,near+3,near-4,near+4]:
        if j<0 or j>=K:continue
        e=2*d+abs(m*(2*j-K)+d*(K-2*i))
        if e<=rescale(o,j,lo,hi) and 2*d+abs(m*(2*j+2-K)+d*(K-2*i))<=rescale(o,j+1,lo,hi):return o,j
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
def generate(k):
 assert k==18
 P=[2,3,5,7,11,13,17]
 M=fac(k-1)
 choices=", ".join(choice(i) for i in range(1,len(options)+1))
 f=f'⟨{A},6,{isqrt(M)},{1<<17},{M.bit_length()},[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)],76,77,[{choices}]⟩'
 def cnt(t):
    return int(t[0]!=0) if len(t)==2 else cnt(t[2])+cnt(t[3])
 def pwr(t):
    p=P[t[0]];b=0;e=t[1]
    while e%p==0:e//=p;b+=1
    assert e==1
    return p,b
 def lean(t):
    if len(t)==2:
       m,j=t
       if not m:return '.keep'
       return f'(.move {choice(m)} {j})'
    p,b=pwr(t)
    return f'(.test {p} {b} {lean(t[2])} {lean(t[3])})'
 seed=f'''import SunJump18

/-!
# Adaptive certificates at length 18

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family18 : Family := {f}

theorem safe18 : Safe 18 family18 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 18 family18 i t xs = true

theorem branch {{i : ℕ}} {{xs : List Cell}} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {{i : ℕ}} (a : Pass i (start family18.fields)) :
    Covered 18 family18 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust18
#print axioms SunAdjust18.safe18
#print axioms SunAdjust18.branch
'''
 yield 'SunFamily18',seed
 names=[]
 for i,t in enumerate(make(18)):
    print(f'position {i}, {cnt(t)} adjusted leaves',flush=True)
    src=[f'''import SunFamily18

/-! # All cases at the anchor site {i} for length 18 -/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
''']
    def split(t,xs,name):
       if cnt(t)<=50:
          src.append(f'''
private def t{name} : Tree := {lean(t)}

private theorem h{name} : Pass {i} {xs} :=
  ⟨t{name}, by decide +kernel⟩
''')
          return 'h'+name
       p,b=pwr(t)
       def edge(yes,side):
          tag=name+side
          src.append(f'private def x{tag} := {xs}.map (refineCell {p} {b} {yes})\n')
          return split(t[2+(yes=='true')],'x'+tag,tag)
       n=edge('false','L');y=edge('true','R')
       return f'(branch {p} {b} {n} {y})'
    proof=split(t,'(start family18.fields)',str(i))
    src.append(f'''
theorem checked18_{i} : Covered 18 family18 {i} {i+1} :=
  sole {proof}

end SunAdjust18
#print axioms SunAdjust18.checked18_{i}
''')
    name=f'SunCase18P{i:02}'
    names.append(name)
    yield name,''.join(src)
 intro=''.join(f'import {n}\n' for n in names)
 proof='checked18_17'
 for i in range(16,-1,-1):proof=f'(combine checked18_{i} {proof})'
 yield 'SunAdaptive18',intro+f"""
/-! # All adaptive anchor positions at length 18 -/
namespace SunAdjust18
theorem adaptive18 (schedules : Jobs 18 family18) : SunRelax.FlexibleAt :=
  adjusted safe18 schedules {proof}
end SunAdjust18
#print axioms SunAdjust18.adaptive18
"""
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--output',type=Path,default=ROOT/'regenerated')
 opt=p.parse_args()
 opt.output.mkdir(exist_ok=True,parents=True)
 for k in [18]:
    for name,source in generate(k):
        (opt.output/(name+'.lean')).write_text(source)
        print(name,flush=True)
