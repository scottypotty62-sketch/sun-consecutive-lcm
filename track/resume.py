#!/usr/bin/env python3
"""Restartable, serial, local Lean build. Use a new private directory per host and toolchain."""
from pathlib import Path
import argparse, fcntl, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
root=Path(__file__).resolve().parents[1]
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def need(ok,detail):
    if not ok: raise RuntimeError(detail)
def run(args,**kw):
    return subprocess.run(args,check=True,**kw)
def atomic(path,data):
    tmp=path.with_suffix('.partial')
    tmp.write_text(json.dumps(data,sort_keys=True)+'\n')
    tmp.replace(path)
def sources(args):
    rows=subprocess.check_output([sys.executable,str(root/'track/closure.py'),args.target],text=True)
    if args.target=='SunResolution':
        need(rows==(root/'track/SunResolution.tsv').read_text(),'Unexpected source list')
    return [s.split('\t') for s in rows.splitlines()[1:]]
def produce(size,folder,rows):
    dest=folder/('sources'+str(size))
    expected=[(h,Path(f).name) for h,k,f in rows if k=='generated' and Path(f).stem.startswith('Sieve%dR'%size)]
    if not expected:return
    if not dest.exists():
        env=os.environ.copy()
        env.pop('SIEVE16_ROWS',None)
        env['PYTHONDONTWRITEBYTECODE']='1'
        with tempfile.TemporaryDirectory(dir=folder) as t:
            wd=Path(t)/'work'
            if size==15:
                shutil.copytree(root/'largereview/sieve15',wd)
                run([sys.executable,'-B','regenerate15.py','--registered-only'],cwd=wd,env=env)
            else:
                run(['bash',str(root/'smallreview/k16/regenerate.sh'),str(root/'snapshot/research/sun-lcm/small/replay16/k16.tsv'),str(wd)],env=env)
            wd.rename(dest)
    for h,name in expected:need(digest(dest/name)==h,name)
def objects(w,n):
    return {p.name:digest(p) for ext in ('.olean','.olean.server','.olean.private','.ir','.ir.sig') if (p:=w/(n+ext)).exists()}
def build(args,folder):
    rows=sources(args)
    env=os.environ.copy()
    if args.project:
        project=args.project.resolve()
        env=json.loads(subprocess.check_output(['lake','env',sys.executable,'-c','import os,json;print(json.dumps(dict(os.environ)))'],cwd=project,text=True).splitlines()[-1])
        env['LEAN_PATH']=os.pathsep.join(str((project/x).resolve()) for x in env.get('LEAN_PATH','').split(os.pathsep) if x)
    env['LEAN_NUM_THREADS']='1'
    version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    need(re.search(r'version 4\.33\.1[, ]',version),version)
    identity={'target':args.target,'version':version,'manifest':digest(root/'SHA256SUMS'),'path':env.get('LEAN_PATH',''),'compiler':digest(Path(shutil.which('lean',path=env.get('PATH'))))}
    cfg=folder/'identity.json'
    if cfg.exists():need(json.loads(cfg.read_text())==identity,'Archive or environment changed. Choose a new build directory.')
    else:
        need(not [p for p in folder.iterdir() if p.name!='.lock'],'Choose a new, empty build directory')
        atomic(cfg,identity)
    w=folder/'build'
    w.mkdir(exist_ok=True)
    env['LEAN_PATH']=os.pathsep.join(filter(None,[str(w),env.get('LEAN_PATH')]))
    done=folder/'checked'
    done.mkdir(exist_ok=True)
    count=0
    missing=False
    for i,(h,kind,f) in enumerate(rows,1):
        n=Path(f).stem
        receipt=done/(n+'.json')
        if receipt.exists():
            need(not missing,'Gap in saved sequence')
            data=json.loads(receipt.read_text())
            need(data['source']==h==digest(w/(n+'.lean')) and data['objects']==objects(w,n) and (w/(n+'.olean')).exists(),n+' changed since compilation')
            continue
        missing=True
        if args.limit and count>=args.limit:
            print('PAUSED',i-1,'of',len(rows),'checked',flush=True)
            return
        src=root/f
        if kind=='generated':
            size=int(n[5:7])
            if size not in prepared:
                produce(size,folder,rows)
                prepared.add(size)
            src=folder/('sources'+str(size))/Path(f).name
        need(digest(src)==h,n+' input mismatch')
        to=w/(n+'.lean')
        shutil.copyfile(src,to)
        for part in objects(w,n):(w/part).unlink()
        print(i,len(rows),n,flush=True)
        start=time.monotonic()
        with (w/(n+'.log')).open('w') as output:
            run(['lean','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',n+'.olean',to.name],cwd=w,env=env,stdout=output,stderr=subprocess.STDOUT)
        log=(w/(n+'.log')).read_text()
        need(not re.search(r'sorryAx|Lean.ofReduce|uses .sorry.|error:',log),n+' diagnostics')
        need((w/(n+'.olean')).exists() and digest(to)==h,n+' output')
        atomic(receipt,{'source':h,'objects':objects(w,n),'elapsed_seconds':round(time.monotonic()-start,2)})
        count+=1
    print((w/(args.target+'.log')).read_text())
    print('PASS',len(rows),'modules for',args.target)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--project',type=Path)
    p.add_argument('--target',default='SunResolution')
    p.add_argument('--limit',type=int,default=0,help='pause after this many new modules, zero for unlimited')
    args=p.parse_args()
    prepared=set()
    folder=args.directory.resolve()
    need(not folder.is_relative_to(root),'Place build directory outside archive')
    folder.mkdir(exist_ok=True,parents=True)
    with (folder/'.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        build(args,folder)
