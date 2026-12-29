#!/usr/bin/env python3
"""Rebuild the private standalone Lean proofs against a prepared Mathlib environment.
From the archive root, run lake env python3 track/rebuild.py inside a pinned project
or use --project PATH from a shell with lake available. See track/REBUILD.md.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parents[1]
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--project',type=Path,help='A Lake project with Mathlib and Lean 4.33.1 ready')
    parser.add_argument('--only',nargs='+',help='named modules and all their internal dependencies')
    parser.add_argument('--list',action='store_true')
    parser.add_argument('--archive',action='store_true',help='include the two earlier standalone short proofs')
    opt=parser.parse_args()
    sources={}
    for folder in ['lean','smallreview/cycle','smallreview/h3','smallreview/h13','smallreview/k16','largereview/sieve15','midreview/lean','smallreview/lean','largereview/lean','largereview','smallreview','midreview']:
        for src in sorted((root/folder).glob('*.lean')):
            if src.stem in sources:
                if src.read_bytes()!=sources[src.stem].read_bytes():
                    raise ValueError('Module name collision '+src.stem)
                continue
            sources[src.stem]=src
    if opt.archive:
        for n in ['SunTen','SunEleven']:
            sources[n]=root/'snapshot/research/sun-lcm/kernel'/(n+'.lean')
    # The large row proofs are represented by deterministic source generators.
    # Include only rows with recorded successful Lean checks.
    packets={}
    dirs={15:root/'largereview/sieve15',16:root/'smallreview/k16'}
    for size,file in [(15,'verified.tsv'),(16,'build.tsv')]:
        registry=dirs[size]/file
        if not registry.exists():continue
        for line in registry.read_text().splitlines()[1:]:
            parts=line.split('\t')
            if not parts or not re.fullmatch(f'Sieve{size}R[0-9]+',parts[0]):continue
            if size==16 and parts[1]!='passed': continue
            digest=parts[2 if size==15 else 4]
            if not re.fullmatch('[0-9a-f]{64}',digest):raise ValueError('Bad hash '+line)
            mod=parts[0]
            packets[mod]=(size,digest)
            sources[mod]=dirs[size]/(mod+'.lean')
    def deps(f):
        if f.stem in packets:
            return ['Sieve15Head' if packets[f.stem][0]==15 else 'SieveHead']
        return re.findall(r'^\s*(?:public +)?import +([A-Za-z0-9_\.]+)',f.read_text(),re.M)
    active=set()
    order=[]
    def visit(n):
        if n in order:return
        if n in active: raise ValueError('Cycle: '+n)
        active.add(n)
        for dep in deps(sources[n]):
            if dep in sources: visit(dep)
            elif not dep.startswith(('Mathlib','Lean','Std','Init','Batteries','Qq','Aesop')): raise ValueError('Missing source: '+dep)
        active.remove(n)
        order.append(n)
    for n in opt.only or sources:visit(n)
    if opt.list:
        for n in order:print(sources[n].relative_to(root))
        return
    env=os.environ.copy()
    if opt.project:
        out=subprocess.check_output(['lake','env',sys.executable,'-c','import os,json;print(json.dumps(dict(os.environ)))'],cwd=opt.project,text=True)
        env=json.loads(out.splitlines()[-1])
        env['LEAN_PATH']=os.pathsep.join(str((opt.project/v).resolve()) for v in env.get('LEAN_PATH','').split(os.pathsep) if v)
    env['LEAN_NUM_THREADS']='1'
    v=subprocess.check_output(['lean','--version'],env=env,text=True)
    if 'version 4.33.1,' not in v and 'version 4.33.1 ' not in v:raise RuntimeError(v)
    print(v,flush=True)
    with tempfile.TemporaryDirectory() as temp:
        wd=Path(temp)
        env['LEAN_PATH']=str(wd)+os.pathsep+env.get('LEAN_PATH','')
        for size in (15,16):
            need=[n for n in order if n in packets and packets[n][0]==size]
            if not need: continue
            generated=wd/('source'+str(size))
            if size==15:
                shutil.copytree(dirs[15],generated)
                subprocess.run([sys.executable,'-B','regenerate15.py','--registered-only'],cwd=generated,check=True)
            else:
                tsv=root/'snapshot/research/sun-lcm/small/replay16/k16.tsv'
                subprocess.run(['bash',str(dirs[16]/'regenerate.sh'),str(tsv),str(generated)],check=True)
            for n in need:
                src=generated/(n+'.lean')
                if hashlib.sha256(src.read_bytes()).hexdigest()!=packets[n][1]:
                    raise ValueError('Generator mismatch '+n)
                sources[n]=src
        for i,n in enumerate(order):
            print(i+1,len(order),n,flush=True)
            f=wd/(n+'.lean')
            shutil.copyfile(sources[n],f)
            cmd=['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',n+'.olean',f.name]
            out=subprocess.run(cmd,cwd=wd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(out.stdout,end='',flush=True)
            if out.returncode or re.search(r'sorryAx|Lean.ofReduce(Bool|Nat)|uses .sorry.',out.stdout):
                raise RuntimeError('Build failed at '+n)
    print('PASS',len(order),'modules')
if __name__=='__main__':main()
