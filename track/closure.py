"""List and hash the project part of a theorem's transitive import closure."""
import sys, subprocess, hashlib, re
from pathlib import Path
root=Path(__file__).resolve().parents[1]
target=sys.argv[1] if len(sys.argv)==2 else 'SunResolution'
if not re.fullmatch(r'Sun[A-Za-z0-9_]+',target):
    raise ValueError('Expected a single Lean module name')
entries=subprocess.check_output([sys.executable,str(root/'track/rebuild.py'),'--list','--only',target],cwd=root,text=True).splitlines()
if not entries or entries[-1]!='lean/'+target+'.lean': raise ValueError(target)
packets={}
for folder,registry,index in [('largereview/sieve15','verified.tsv',2),('smallreview/k16','build.tsv',4)]:
    for row in (root/folder/registry).read_text().splitlines()[1:]:
        cells=row.split('\t')
        if not re.fullmatch(r'Sieve1[56]R\d+',cells[0]): continue
        if index==4 and cells[1]!='passed': continue
        name=folder+'/'+cells[0]+'.lean'
        if name in packets: raise ValueError('Duplicate entry '+name)
        packets[name]=cells[index]
print('SHA256\tOrigin\tRelative path')
for entry in entries:
    path=root/entry
    if entry in packets:
        value=packets[entry]
        if path.exists() and hashlib.sha256(path.read_bytes()).hexdigest()!=value:
            raise ValueError('Source mismatch '+entry)
        origin='generated'
    else:
        value=hashlib.sha256(path.read_bytes()).hexdigest()
        origin='included'
    print(value,origin,entry,sep='\t')
