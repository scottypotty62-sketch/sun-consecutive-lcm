"""Read only the two raw JSON tables as data, with pinned bytes."""
import json, os
from pathlib import Path
from hashlib import sha256
ROOT = Path(__file__).resolve().parent
def src():
    if 'SUN_LCM' in os.environ: return Path(os.environ['SUN_LCM']).resolve()
    return (ROOT/'../snapshot/research/sun-lcm').resolve()
def check(b,why):
    if not b: raise ValueError(why)
def raw(name):
    f=src()/'tail'/name
    expect={'nets.json':'a68acc46e1e7bef7417580d4016443c0968aeb5f562211486ff552ff3709e96c',
        'dyadic.json':'98b31f58d1dba39e6c0a32cf5d0d44002f12dcb7808dc34fa908c6129d468254'}
    b=f.read_bytes()
    check(sha256(b).hexdigest()==expect[name],f)
    return json.loads(b)
