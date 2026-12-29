"""Length-17 rational rescaling. Exhaustive branch tree from a fixed menu."""
from math import prod,factorial as fac,gcd,isqrt
from functools import lru_cache
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
def setup(t):
 global A,options,tag
 tag = 'A' if t==360 else 'B'
 A=t<<17
 options=[tuple(row) for row in json.loads((ROOT/f'newcert/opts17_{t}.json').read_text())]
 jobs=json.loads((ROOT/'newcert/plan17.json').read_text())
 assert all(A%d==0 and [A//d*m,m,P,l,q,D,0] in [r[1:] for r in jobs] for m,d,P,l,q,D in options)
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
 layers=[10,5,3,3,2,1]
 pi=len(P)
 ps=[[p**v(fac(i)*fac(K-i),p) for p in P] for i in range(k)]
 def direct(i,lo,hi):
    c=1
    for a,p in enumerate(P[:-1]):
      h=H[a]
      if hi[a] and (h%hi[a]==0 or (p*h%hi[a]==0 and (abs(2*i-K)>=h))): continue
      c*=ps[i][a]
    W=1350000
    return 100*(A+abs(2*i-K)*c+K*W)<=43*16*(A-c-W) and 63*A<=100*(A-c-W)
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
      E=min(4780000,c+169000)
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
        if j<0 or j>K:continue
        e=d+abs(m*(2*j-K)+d*(K-2*i))
        if e<=rescale(o,j,lo,hi):return o,j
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
 assert k==17
 P=[2,3,5,7,11,13]
 M=fac(k-1)
 choices=", ".join(choice(i) for i in range(1,len(options)+1))
 f=f'⟨{A},6,4611000,27680,{M.bit_length()},[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1)],63,57,[{choices}]⟩'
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
 seed=f'''import SunGate17

/-!
# Adaptive certificates at length 17

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust17{tag}
open SunAdjust SunAdjust17
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family17 : Family := {f}

theorem safe17 : Safe 17 family17 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 17 family17 i t xs = true

theorem branch {{i : ℕ}} {{xs : List Cell}} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {{i : ℕ}} (a : Pass i (start family17.fields)) :
    Covered 17 family17 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust17{tag}
#print axioms SunAdjust17{tag}.safe17
#print axioms SunAdjust17{tag}.branch
'''
 yield f'SunFamily17{tag}',seed
 names=[]
 for i,t in enumerate(make(17)):
    print(f'position {i}, {cnt(t)} adjusted leaves',flush=True)
    src=[f'''import SunFamily17{tag}

/-! # All cases at the anchor site {i} for length 17 -/
namespace SunAdjust17{tag}
open SunAdjust SunAdjust17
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
    proof=split(t,'(start family17.fields)',str(i))
    src.append(f'''
theorem checked17_{i} : Covered 17 family17 {i} {i+1} :=
  sole {proof}

end SunAdjust17{tag}
#print axioms SunAdjust17{tag}.checked17_{i}
''')
    name=f'SunCase17{tag}P{i:02}'
    names.append(name)
    yield name,''.join(src)
 intro=''.join(f'import {n}\n' for n in names)
 proof='checked17_16'
 for i in range(15,-1,-1):proof=f'(combine checked17_{i} {proof})'
 yield f'SunAdaptive17{tag}',intro+f"""
/-! # All adaptive anchor positions at length 17 -/
namespace SunAdjust17{tag}
open SunAdjust17
theorem adaptive17 : Covered 17 family17 0 17 :=
  {proof}
end SunAdjust17{tag}
#print axioms SunAdjust17{tag}.adaptive17
"""
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--output',type=Path,default=ROOT/'regenerated')
 opt=p.parse_args()
 opt.output.mkdir(exist_ok=True,parents=True)
 for t in [360,180]:
    setup(t)
    for name,source in generate(17):
        (opt.output/(name+'.lean')).write_text(source)
        print(name,flush=True)
