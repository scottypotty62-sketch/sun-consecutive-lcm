"""Greedy farthest endpoint choice among all translated intervals and reflections."""
from heapq import heapify,heapreplace
from math import lcm
from pathlib import Path
from gen_bands import rows
import json,sys

def select(k):
    table=rows(f'short{k}')
    T=lcm(*(P*S for P,S,_,_ in table.values()))
    events=[]
    for i,(P,S,R,pairs) in sorted(table.items()):
        m=P*S
        for j,(a,b) in enumerate(pairs):
            for r,c in enumerate((a+S*R,1-b-S*R)):
                events.append((c%m-m,m,b-a,i,j,r))
    heapify(events)
    pos=0;steps=[];used={}
    while pos<T:
        best=(pos,0,0,0)
        while events[0][0]<=pos:
            x,m,w,i,j,r=events[0]
            best=max(best,(x+w,i,j,r))
            heapreplace(events,(x+m,m,w,i,j,r))
        u,i,j,r=best
        if u<=pos:raise ValueError(('uncovered',k,pos))
        used.setdefault(i,set()).add(j)
        steps.append((pos,u,i,j,r))
        pos=u
    need={i:[table[i][3][j] for j in sorted(js)] for i,js in sorted(used.items())}
    cells={(i,a,b):j for i,v in need.items() for j,(a,b) in enumerate(v)}
    simple=[[x,u,i,cells[(i,)+table[i][3][j]],r] for x,u,i,j,r in steps]
    Path(f'needed{k}.json').write_text(json.dumps(need))
    Path(f'steps{k}.json').write_text(json.dumps(simple))
    print(k,T,len(need),'rows',sum(map(len,need.values())),'pairs',len(steps),'steps',sum(s[-1] for s in steps),'negative')
    return T,need,simple

if __name__=='__main__':select(int(sys.argv[1]))
