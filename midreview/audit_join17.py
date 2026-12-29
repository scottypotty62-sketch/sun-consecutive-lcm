"""Independent length-17 owner menu cross-check.

Run with a path to the project directory containing SunCase17{A,B}P*.lean.
Read the supplied Lean witness trees, without running the tree generator.
This program verifies numeric obligations. Lean also checks the proof
connecting those obligations to the actual owners and their coefficients.
"""
from pathlib import Path
from collections import Counter
from math import factorial, gcd, lcm, prod
from functools import lru_cache
import json,sys,re
root=Path(sys.argv[1])
jobs=json.loads(Path('plan17.json').read_text())
assert [j[0]for j in jobs]==list(range(1,31))
assert len(set(tuple(j[1:])for j in jobs))==30
prices=[factorial(i)*factorial(16-i)for i in range(17)]
ps=(2,3,5,7,11,13)
H=(16,9,5,7,11,13)
def pk(n,p):
 r=1
 while n%p==0:n//=p;r*=p
 return r
caps=[{p:pk(n,p)for p in ps}for n in prices]
def div(a,b):return a!=0 and b%a==0
def enough(T,W,e,a,c,E,l,q,D):
 C=c+E+2917
 Z=abs(2*a-16)*c+16*(E+2917)
 assert 100*C+l*(T-D)<=100*T
 assert 100*(e*T+W*Z)+W*(100-q)*16*C<=W*(100-q)*16*T
def branch(state,p,b,on):
 ix=ps.index(p)
 lo,hi=state[ix]
 return state[:ix]+(((p**b,hi)if on else(lo,p**b)),)+state[ix+1:]
def base(S,i,xs):
 c=1
 for p,h,(lo,hi)in zip(ps,H,xs):
  if p==13 or div(hi,h) or (h<abs(2*i-16) and div(hi,p*h)):continue
  if p==2 and i in (0,16) and div(hi,32):continue
  c*=caps[i][p]
 enough(S,1,1,i,c,1347000,63,57,0)
 # In the five-distinct-owners branch, every payment is at most 32768.
 enough(S,1,1,i,32768,1347000,68,75,0)
@lru_cache(None)
def new_cost(d,xs):
 return tuple((lo*pk(d,p),hi*pk(d,p))for (lo,hi),p in zip(xs,ps))
def move(S,i,xs,choice,j):
 m,d,P,l,q,D=choice
 assert 0<m and 0<d and 0<=j<=16 and S%d==0 and lcm(*(a for a,b in xs))%m==0
 T=m*(S//d)
 e=d+abs(2*m*j+d*16-m*16-d*2*i)
 assert T<=factorial(16) and e<m*16
 ys=new_cost(d,xs)
 anchored=[p for p,(lo,_)in zip(ps,ys)if lo>gcd(lo,m)*max(j,16-j)]
 assert min(6,7-len(anchored))<=P
 assert D==0 or (anchored and D<=prod(caps[j][p]for p in anchored))
 for a in range(17):
  c=1
  for p,h,(lo,hi) in zip(ps,H,ys):
   if a==j:
    if div(hi,m*h) or (h<=max(j,16-j) and div(hi,m*p*h)):continue
   else:
    dist=m*abs(a-j)
    if dist%lo or (div(hi,m*h) and div(hi,dist)):continue
   c*=caps[a][p]
  enough(T,m,e,a,c,min(c,4611000)+6*27680,l,q,D)
def numbers(s):return tuple(map(int,re.findall('[0-9]+',s)))
def parse(s):
 return iter(re.findall(r'h[0-9]+[LR]*|branch|\.keep|\.test|\.move|[0-9]+',s))
def family(tag,S):
 fam=(root/f'SunFamily17{tag}.lean').read_text().split('def family17 : Family := ')[1].splitlines()[0]
 assert numbers(fam)[:19]==(S,6,4611000,27680,45,2,4,3,2,5,1,7,1,11,1,13,1,63,57)
 ds={}
 for txt in re.findall('⟨([0-9,]+)⟩',fam):
  c=numbers(txt)
  m,d,P,l,q,D=c
  assert S%d==0 and len(c)==6
  ds[c]=next(j[0]for j in jobs if j[1:]==[m*(S//d),m,P,l,q,D,0])
 assert len(ds)==13
 for P,l,q in [(4,63,57),(5,68,75)]:assert any(j[1:]==[S,1,P,l,q,0,1] for j in jobs)
 counter=Counter()
 same=Counter()
 for i in range(17):
  name=f'SunCase17{tag}P{i:02}'
  text=(root/(name+'.lean')).read_text()
  start=((1,0),)*6
  states={str(i):start}
  for x,y,p,b,on in re.findall(r'private def x(\w+) := (?:x(\w+)|\(start family17.fields\))\.map \(refineCell (\d+) (\d+) (true|false)\)',text):
   states[x]=branch(states[y or str(i)],int(p),int(b),on=='true')
  parts=dict(re.findall(r'private def t(\w+) : Tree := (.+)',text))
  def walk(tokens,xs):
   t=next(tokens)
   if t.startswith('h'):
    key=t[1:]
    assert states[key]==xs
    subtree=parse(parts.pop(key))
    walk(subtree,xs)
    assert next(subtree,None)is None
   elif t in ('branch','.test'):
    p,b=int(next(tokens)),int(next(tokens))
    walk(tokens,branch(xs,p,b,False))
    walk(tokens,branch(xs,p,b,True))
   elif t=='.keep':
    counter[0]+=1;base(S,i,xs)
   else:
    assert t=='.move'
    c=tuple(int(next(tokens))for _ in range(6))
    j=int(next(tokens))
    counter[ds[c]]+=1
    if c[0]==c[1]:same[ds[c]]+=1
    move(S,i,xs,c,j)
  tokens=parse(text.split('  sole ')[1].splitlines()[0])
  walk(tokens,start)
  assert not parts and next(tokens,None)is None
 assert set(counter)-{0}==set(ds.values())
 print(tag,'slope',S, 'sites',17,'kept',counter[0],'moved',sum(counter.values())-counter[0],'same-slope moves',sum(same.values()),'total',sum(counter.values()))
 return set(ds.values())
if __name__=='__main__':
 used=family('A',360<<17)|family('B',180<<17)
 assert used==set(range(5,31))
 print('All 26 ordinary and four restricted schedule types matched.')
