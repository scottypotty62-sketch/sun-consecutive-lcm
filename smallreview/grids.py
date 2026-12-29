"""Audit the *separate* Lean grid counts and membership for k=10 and 11.

The only parsed witness data are small lists from the declarations menu
and centers. Stored supports, combined bit masks and proofs are not used.
"""
from math import factorial,gcd,prod
from pathlib import Path
from time import process_time
from early import powers,part
from union import check
import re,sys

def parse(text):
    menu_section=text.split('def menu ',1)[1].split('def spread ',1)[0]
    table=text.split('def centers ',1)[1].split('| _ =>',1)[0]
    menu={int(i):tuple(map(int,l.split(','))) for i,l in re.findall(r'\| (\d+) => \[([^\]]*)\]',menu_section)}
    centers={}
    for key,z in re.findall(r'\| (\d+) => \[([^\]]*)\]',table):
        cells=[tuple(map(int,x.split(','))) for x in re.findall(r'⟨([^⟩]*)⟩',z)]
        check(z.count('⟨')==len(cells),'unparsed center')
        use=divmod(int(key),1024)
        check(use not in centers,'duplicate key')
        centers[use]=cells
    called=[(int(r),int(e)) for r,e in re.findall(r'private theorem w\d+ : cert \d+ = row (\d+) (\d+) :=',text)]
    check(sorted(called)==sorted(centers),'grid list versus invoked rows')
    return menu,centers

def run(k,path,S,q,expected):
    menu,centers=parse(path.read_text())
    P=60;m=P*S;K=S//q
    bounds=[factorial(i)*factorial(k-1-i) for i in range(k)]
    ps=[p for p in powers(k) if p<k]
    H={p:max(p**j for j in range(1,k+1) if p**j<=k) for p in ps}
    middle=list(range(k-7,7))
    accepted=activated=0
    support=0
    def expand(word):
        if word not in cache:cache[word]=int(('0'*(q-1)).join(format(word,'b')),2)
        return cache[word]
    for (r,e),cells in centers.items():
        check(0<=r<P,'start')
        must=[prod(part(A,p) for p in ps if (r+i)%gcd(P,H[p])==0) for i,A in enumerate(bounds)]
        extra=[(7*(e>>i&1) if k==10 else (e%64 if e//64==i else 0)) for i in range(k)]
        check(all(extra[i]==0 for i in middle),'central offset')
        cache={}
        A={0:1}
        for i in range(k):
            if i in middle:continue
            choices=[]
            for a in menu[min(i,k-1-i)]:
                c=q*a+extra[i]
                if c and c%must[i]==0 and bounds[i]%c==0:choices.append(a)
            B={}
            for a in choices:
                for s,t in A.items():
                    if s+a<=K:B[s+a]=B.get(s+a,0)|(t<<(i*a))
            A=B
        for cell in cells:
            check(len(cell)==len(middle),'wrong tuple arity')
            C=extra.copy()
            for i,a in zip(middle,cell):
                check(a>0 and a%must[i]==0 and bounds[i]%a==0,'invalid middle coefficient')
                C[i]=a
            y=S-sum(C)
            check(y>=0 and y%q==0,'unmatched central mass')
            accepted+=1
            word=A.get(y//q,0)
            if word:activated+=1
            origin=r*S+sum(i*c for i,c in enumerate(C))
            support|=expand(word)<<origin
    count=(len(centers),accepted)
    check(count==expected,('table counts',count))
    mask=(1<<m)-1
    support=(support|support>>m)&mask
    reflected=int(format(support,f'0{m}b')[::-1],2)
    all_classes=support|(reflected<<1)&mask
    check(all_classes==mask,('uncovered',m-all_classes.bit_count()))
    print('PASS',k,'grids',count[0],'valid middle entries',accepted,'with partners',activated,
          'period',m,'positive',support.bit_count(),'after reflection',all_classes.bit_count(),
          'cumulative CPU',round(process_time(),2),flush=True)
if __name__=='__main__':
    top=Path(sys.argv[1]) if len(sys.argv)>1 else Path('../snapshot/research/sun-lcm')
    run(10,top/'kernel/SunTen.lean',7560,14,(24,2405))
    run(11,top/'kernel/SunEleven.lean',42000,56,(42,1027))
