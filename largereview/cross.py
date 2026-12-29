"""Separate replay for a compact file of paths from the fresh descent."""
from pathlib import Path
import tempfile,subprocess,sys,gzip
from certificates import buckets
from input import ROOT,check,raw

def convert(data):
    rows=[]
    for i,row in enumerate(data):
        if len(row)==5:
            x,_,a,b,z=row
            values=[i+1,1,len(z)//2,x,a,b]+z
        else:
            e,z=row
            values=[i+1,2,len(z)//2,e]+z
        check(len(z)%2==0 and all(type(v)==int for v in values),'bad raw data')
        rows.append(' '.join(map(str,values))+'\n')
    return ''.join(rows)
def verify(f):
    data=raw('nets.json')
    check(len(data)==105,'certificate count')
    buckets([(i,row) for i,row in enumerate(data) if len(row)==5])
    with tempfile.TemporaryDirectory() as tmp:
        program=Path(tmp)/'check'
        subprocess.run(['g++','-Wall','-Wextra','-O3','-std=c++17',str(ROOT/'rerun.cpp'),
                    '-lgmpxx','-lgmp','-o',str(program)],check=True)
        body=gzip.decompress(f.read_bytes()).decode('ascii') if f.suffix=='.gz' else f.read_text()
        subprocess.run([str(program)],check=True,input=convert(data)+body,text=True)

if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'paths.gz')
