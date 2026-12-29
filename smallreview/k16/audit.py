"""Check regenerated-source digests and their exact SunBands16 interface."""
from pathlib import Path
from hashlib import sha256
from render import CHUNK,source_rows,module,render
import ast, json, re,sys
def audit(tsv,rows,bands,manifest):
    src=source_rows(tsv)
    lean=Path(bands).read_text()
    decl={int(i):ast.literal_eval(bs) for i,bs in re.findall(r'def needed16_(\d+) : List \(ℕ × ℕ\) := (\[.*\])',lean)}
    predicates={int(i):(int(r),int(s),int(id2)) for i,r,s,id2 in re.findall(
        r'def Needed16_(\d+) : Prop := Band 16 522547200000 2520 (\d+) (\d+) needed16_(\d+)',lean)}
    assert len(decl)==len(predicates)==len(src)==1220
    assert sum(map(len,decl.values()))==2040
    for j,r,s,xs in src:
        assert decl[j]==xs and predicates[j]==(r,s,j)
    print('PASS SunBands16 has exactly 1220 matched rows and 2040 intervals',flush=True)
    known={row[0]:row[-1] for row in (line.split() for line in Path(manifest).read_text().splitlines()) if row[1]=='passed'}
    for n,start in enumerate(range(0,len(src),CHUNK)):
        f=module(n)
        b=render(src,rows,start).encode()
        h=sha256(b).hexdigest()
        assert known.get(f,h)==h
        print(f,len(b),h,'match' if f in known else 'generated',flush=True)
if __name__=='__main__':
    audit(*sys.argv[1:])
