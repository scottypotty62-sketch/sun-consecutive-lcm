"""Validate a selected subcover against unshortened row witnesses."""
import sys,time,re
from itertools import zip_longest
from pathlib import Path
from union import TEST, read, cover, total, check

def subset(old,new):
    with open(old) as f,open(new) as g:
        rows=kept=orig=used=0
        for u,v in zip_longest(f,g):
            check(u and v,'length mismatch')
            rows+=1
            x,y=list(map(int,u.split())),list(map(int,v.split()))
            mark=4+x[3]
            check(x[:mark]==y[:mark],'changed source metadata')
            check(len(y)>=mark and (len(y)-mark)%2==0,'malformed retained list')
            runs=set(zip(x[mark::2],x[mark+1::2]))
            picked=set(zip(y[mark::2],y[mark+1::2]))
            check(picked<=runs and 2*len(picked)==len(y)-mark,'new or duplicate runs')
            orig+=len(runs);kept+=len(picked);used+=bool(picked)
        print('validated',rows,'rows and selected',kept,'of',orig,'intervals in',used,'nonempty rows',flush=True)
def main():
    k=int(sys.argv[1])
    full,short=f'tmp/r{k}',f'tmp/short{k}'
    start=time.process_time()
    subset(full,short)
    arcs=read(k,short,999999,allow_empty=True)
    print('k',k,'top',999999,'merged runs',sum(map(len,arcs.values())),'strides',len(arcs),'period',TEST[k][1],'cpu',time.process_time()-start,flush=True)
    ladder=Path(f'logs/prune{k}.log').read_text()
    stages=[tuple(map(int,m)) for m in re.findall(r'^period (\d+) gaps (\d+) volume (\d+)',ladder,re.M)]
    gaps,chain=cover(TEST[k][1],arcs,mode=tuple(x[0] for x in stages))
    check(chain==stages,'independent uncovered counts disagree')
    print('uncovered',total(gaps),'examples',gaps[:4],'cpu',time.process_time()-start,flush=True)
    check(not gaps,'selected intervals fail global check')
    print('PASS',k,'using selected intervals')
if __name__=='__main__':main()
