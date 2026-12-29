#!/usr/bin/env python3
"""Check Git blob identities, original receipts and the exact edits for standalone Lean."""
from pathlib import Path
from hashlib import sha256,sha1
import json
if not __debug__:raise RuntimeError('Enable assertions')
root=Path(__file__).resolve().parents[1]
inputs=root/'snapshot'/'left-to-solve'
latest=root/'lean'
def blob(b):
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

q=(latest/'SunQuestion.lean').read_text()
q=q.replace('def Question : Prop := ','theorem main : ').replace(' ↔ N ≤ n)\n\nend OMA.S_mo_507228_c2',' ↔ N ≤ n) := by\n  sorry\n\nend OMA.S_mo_507228_c2')
assert sha256(q.encode()).hexdigest()=='07000372b5694889bf1b15d8929203a7ea98e54776d21a2efd606cf420c501e4'
assert blob(q.encode())=='4c0f9fff38a6b992f553b63acbf27809edb5de07'
print('PASS corrected question',blob(q.encode()))
for p in json.loads((root/'track'/'pr-check.json').read_text()):
    path=inputs/p['path']
    assert blob(path.read_bytes())==p['actual']==p['local']
    sidecar=root/'snapshot'/'verification'/'checks'/path.stem
    receipt=json.loads((sidecar/'verdict.json').read_text())
    assert receipt['ok'] and receipt['file']==p['path']
    assert (sidecar/'checked.sha256').read_text().split()[0]==sha256(path.read_bytes()).hexdigest()
    inp=path.read_text()
    if 'reductions/' in p['path']:
        tag='SunReduction'
        change=inp.replace('import OMAStatements.S_mo_507228_c2','import SunQuestion').replace('type_of% @OMA.S_mo_507228_c2.main','OMA.S_mo_507228_c2.Question')
        change+='\n#print axioms OMA.R_mo_507228_c2_R2.main\n'
    else:
        h=path.stem.split('.')[-1]
        tag={'H1':'SunShort','H2':'SunGrids'}[h]
        change=inp.replace('import OMAReductions.R_mo_507228_c2_R2','import SunReduction').replace('theorem OMA.solution :','theorem OMA.short'+h+' :')
        change+='\n#print axioms OMA.short'+h+'\n'
        if h=='H1':
            change=change.replace('private lemma divSum_zero : ∀','private lemma divSum_zero {F : ℕ} : ∀')
    if (latest/(tag+'.lean')).exists():
        assert (latest/(tag+'.lean')).read_text()==change
        print('PASS',tag,p['actual'],'earlier verdict and standalone edits')
    else: print('PASS',tag,p['actual'],'earlier verdict only, standalone rebuild pending')

# Reconstruct the exact upstream text from the duplicate target check.
if (latest/'SunTargetCheck.lean').is_file():
    checked=(latest/'SunTargetCheck.lean').read_text()
    assert checked.startswith('import SunResolution\n\n')
    ending='\n#print axioms TargetCheck.S_mo_507228_c2.main\n'
    assert checked.endswith(ending)
    checked=checked.removeprefix('import SunResolution\n\n').removesuffix(ending)
    assert checked.count('  exact SunResolution.original')==1
    checked=checked.replace('TargetCheck.S_mo_507228_c2','OMA.S_mo_507228_c2').replace('  exact SunResolution.original','  sorry')
    assert checked==q
    print('PASS duplicated target reconstructed from SunTargetCheck')
