"""Search for the scale partition at length 21."""
from math import prod,factorial as fac,gcd,isqrt
from functools import lru_cache
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
parameters={1: (8, 80, 86), 2: (7, 71, 85), 3: (7, 71, 85), 4: (7, 71, 85), 5: (7, 80, 86), 6: (7, 80, 86), 7: (7, 80, 86), 11: (7, 80, 86), 32: (7, 86, 89), 77: (6, 61, 83), 8: (7, 80, 86), 9: (7, 80, 86), 10: (7, 80, 86), 12: (7, 80, 86), 13: (7, 80, 86), 14: (7, 80, 86), 15: (7, 80, 86), 16: (7, 80, 86), 17: (7, 86, 89), 18: (7, 86, 89), 21: (7, 86, 89), 33: (6, 61, 83), 42: (6, 61, 83), 49: (6, 61, 83), 64: (6, 61, 83), 72: (6, 61, 83), 128: (6, 61, 83), 1024: (5, 61, 83), 1152: (5, 61, 83)}
plans={21:(1<<35,{m:(8-v[0],) for m,v in parameters.items()})}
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
 layers=[12 if p==2 else 4 if p==3 else 2 if p<=11 else 1 for p in P]
 pi=len(P)
 E=isqrt(M)+pi*(1<<((M.bit_length()+2)//3))+k+3320
 ps=[[p**v(fac(i)*fac(K-i),p) for p in P] for i in range(k)]
 def good(m,j,c,e):
    l=parameters[m][1]
    f=100-parameters[m][2]
    T=A*m;R=T-c-E
    return l*T<=100*R and 100*(e*T+m*(abs(2*j-K)*c+K*E))<=m*f*K*R
 def direct(i,lo,hi):
    c=1
    for a,p in enumerate(P):
      h=H[a]
      if hi[a] and (h%hi[a]==0 or (p*h%hi[a]==0 and (abs(2*i-K)>h or (p==3 and 9<=i<=11)))): continue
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
      l=parameters[m][1]
      f=100-parameters[m][2]
      R=T-c-E
      if l*T>100*R:return -1
      limits=min(limits, m*(f*K*R-100*(abs(2*j-K)*c+K*E))//(100*T))
      if limits<1:return -1
    return limits
 scan=[(i,H[i]*P[i]**u) for i in range(pi) for u in range(layers[i])]
 def leaf(i,lo,hi):
    if direct(i,lo,hi):return 0,i
    z=prod(lo)
    for m in opts:
      if z%m:continue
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
        used.add(t[0] or 1)
        return int(t[0]!=0)
    return visit(t[2])+visit(t[3])
 count=list(map(visit,trees))
 work=[(m,pi-opts[m][0]) for m in sorted(used)]
 def convert(t):
    if len(t)==2:
      m,j=t
      return '.keep' if m==0 else f'(.move {m} {j} {pi-opts[m][0]})'
    idx,e,no,yes=t
    p=P[idx];b=0
    while e%p==0:e//=p;b+=1
    assert e==1
    return f'(.test {p} {b} {convert(no)} {convert(yes)})'
 return f'⟨{A},{pi},{u},{v},{w},{list(zip(P,H))},{work}⟩',[convert(t) for t in trees],count

def generate(k):
 assert k==21
 f,trees,counts=vals(k)
 P=[2,3,5,7,11,13,17,19]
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
       return f'(.move {m} {j} {parameters[m][0]})'
    p,b=pwr(t)
    return f'(.test {p} {b} {lean(t[2])} {lean(t[3])})'
 seed=f'''import SunJump21

/-!
# Adaptive certificates at length 21

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family21 : Family := {f}

theorem safe21 : Safe 21 family21 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 21 family21 i t xs = true

theorem branch {{i : ℕ}} {{xs : List Cell}} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {{i : ℕ}} (a : Pass i (start family21.fields)) :
    Covered 21 family21 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust21
#print axioms SunAdjust21.safe21
#print axioms SunAdjust21.branch
'''
 yield 'SunFamily21',seed
 names=[]
 for i,t in enumerate(make(21)):
    assert cnt(t)==counts[i] and lean(t)==trees[i]
    src=[f'''import SunFamily21

/-! # All cases at the anchor site {i} for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
''']
    def split(t,xs,name):
       if cnt(t)<=75:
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
    proof=split(t,'(start family21.fields)',str(i))
    src.append(f'''
theorem checked21_{i} : Covered 21 family21 {i} {i+1} :=
  sole {proof}

end SunAdjust21
#print axioms SunAdjust21.checked21_{i}
''')
    name=f'SunCase21P{i:02}'
    names.append(name)
    yield name,''.join(src)
 intro=''.join(f'import {n}\n' for n in names)
 proof='checked21_20'
 for i in range(19,-1,-1):proof=f'(combine checked21_{i} {proof})'
 yield 'SunAdaptive21',intro+f"""
/-! # All adaptive anchor positions at length 21 -/
namespace SunAdjust21
theorem adaptive21 (schedules : Jobs 21 family21) : SunExact.BlockAt 21 :=
  adjusted safe21 schedules {proof}
end SunAdjust21
#print axioms SunAdjust21.adaptive21
"""
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--output',type=Path,default=ROOT/'regenerated')
 opt=p.parse_args()
 opt.output.mkdir(exist_ok=True,parents=True)
 for k in [21]:
    for name,source in generate(k):
        (opt.output/(name+'.lean')).write_text(source)
        print(name,flush=True)
