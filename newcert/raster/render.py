"""Serialize the two independent supports for each chosen row."""
import sys,json,gzip
from pathlib import Path
def raster(row,k,D):
 idx=row['id']
 src=f'''import SunRaster

/-! # Support inclusions for row {idx} at length {k} -/
namespace SunCheck{k}
open SunRaster
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false
'''
 for s,key in zip(['L','H'],['left','right']):
    g=row[key];p,*xs=g['slots']
    e=f'{s}{idx}'
    src+=f"""
def grid{e} : Grid := ⟨{g["width"]}, {g["t"]}, {tuple(p)}, {list(map(tuple,xs))}, {g["bits"]}⟩
theorem done{e} : grid{e}.ok = true := by decide +kernel
#print axioms done{e}
"""
 src+=f"\nend SunCheck{k}\n"
 name=f'Raster{k}R{idx:03}'
 path=D/(name+'.lean')
 if not path.exists() or path.read_text()!=src:path.write_text(src)
 return name
if __name__=='__main__':
 D=Path(sys.argv[1]);k=int(sys.argv[2]);D.mkdir(parents=True,exist_ok=True)
 for row in json.load(gzip.open(Path(__file__).parent/f'k{k}.json.gz')):
    print(raster(row,k,D))
