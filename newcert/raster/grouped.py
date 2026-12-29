"""Produce grouped connector proofs for a list of selected records.

Every group imports its low and high raster supports. This changes only the
placement of the declarations, which are identical to connect.make().
"""
from pathlib import Path
import json,gzip,sys
from connect import make
from render import raster
def group(k,rows,required,D):
    T={14:5443200000,15:25401600000}[k]
    deps=[f'import SunBands{k}','import SunRasterBands']
    body=[]
    for row in rows:
       i=row['id']
       deps.append(f'import Raster{k}R{i:03}')
       _,txt,n=make(row,required[str(i)],T)
       body.append(txt[txt.index("namespace SunCheck"):])
    name=f"LocalK{k}G{rows[0]['id']:03}"
    src='\n'.join(deps+['']+body)
    path=D/(name+'.lean')
    if not path.exists() or path.read_text()!=src:path.write_text(src)
    return name
def assemble(k,groups,ids,D):
    name=f'SunComplete{k}'
    proofs=' '.join(f"selected{i}" for i in ids)
    deps=''.join(f'import {g}\n' for g in groups)
    src=deps+f"""import SunCover{k}

namespace SunCheck{k}

theorem cover : SunRows.Cover {k} :=
  SunBands.cover{k} {proofs}

end SunCheck{k}
#print axioms SunCheck{k}.cover
"""
    path=D/(name+'.lean')
    if not path.exists() or path.read_text()!=src:path.write_text(src)
    return name
def main(D,k,size):
    D.mkdir(exist_ok=True,parents=True)
    ds=Path(__file__).parent
    req=json.load(open(ds/f'needed{k}.json'))
    data=json.load(gzip.open(ds/f'k{k}.json.gz'))
    ids=[row['id'] for row in data]
    assert sorted(map(int,req))==ids
    groups=[]
    for n in range(0,len(ids),size):
       part=data[n:n+size]
       for row in part:print(raster(row,k,D),flush=True)
       groups.append(group(k,part,req,D))
       print(groups[-1],flush=True)
    print(assemble(k,groups,ids,D))
if __name__=='__main__':main(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
