"""Generate compressed rank-gap witnesses for terminal pair spacing."""
from pathlib import Path
from itertools import combinations,accumulate
import sys

def witness(k,n,d,m):
    x=[0,*accumulate(1+((m>>i)&1) for i in range(n))]
    if x[-1]>=k:return 0
    starts=[i for i in range(n) if x[i]+1==x[i+1]]
    for a,b in combinations(starts,2):
        if x[b]-x[a]<d or b<a+2:continue
        y=[i for i in range(n+1)if i not in (a,a+1,b,b+1)]
        p,q,r,s=y[0],y[1],y[-2],y[-1]
        if x[p]+n<=x[s] and x[q]+n<=x[r]+2:
            return sum(z<<(4*i)for i,z in enumerate((a,b,p,q,r,s)))
    raise ValueError((k,n,d,m))

def write(k,n,d,offset=0,len_lim=None):
    size=1<<n if len_lim is None else len_lim
    name=f'gaps{k}_{n}_{d}'
    title=f'SunGap{k}P{k-1-n}'
    if len_lim is not None:
        name+='demo';title+='Demo'
    lines=['import SunGapKernel','',f'/-! # Spacing for {n+1} free sites at length {k}. -/','namespace SunGaps','set_option maxHeartbeats 6000000','set_option maxRecDepth 32000','']
    batch=min(128,size)
    for lo in range(offset,offset+size,batch):
        w=sum(witness(k,n,d,lo+i)<<(24*i)for i in range(batch))
        lines.extend([f'private theorem {name}_{lo} : Covered {k} {n} {d} {lo} {batch} :=',f'  chunk (w := {hex(w)}) (by decide +kernel)',''])
    def join(a,b):
        if b==batch:return f'{name}_{a}'
        t=join(a,b//2);u=join(a+b//2,b//2)
        return f'(join (b := {b//2}) (c := {b//2}) {t} {u})'
    lines.extend([f'theorem {name} : Covered {k} {n} {d} {offset} {size} :=', '  '+join(offset,size),'',f'#print axioms {name}','end SunGaps',''])
    Path(title+'.lean').write_text('\n'.join(lines))
    print(title,flush=True)
if __name__=='__main__':
 if not sys.argv[1:]:
    for k,n,d in [(19,11,3),(19,12,5),(19,13,6)]:
        write(k,n,d)
 else:
    write(*map(int,sys.argv[1:]))
