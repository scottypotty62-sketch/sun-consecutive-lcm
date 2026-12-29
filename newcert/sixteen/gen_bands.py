"""Emit the exact list of local intervals for the global sweep."""
from pathlib import Path
import json

def rows(file):
    out={}
    for line in Path(file).read_text().splitlines():
        i,P,S,sign,R,*rest=map(int,line.split())
        assert i not in out and len(rest)%2==0 and sign==1
        if not rest:continue
        pairs=list(zip(rest[::2],rest[1::2]))
        assert all(0<=a<b for a,b in pairs)
        out[i]=P,S,R,pairs
    return out

def generate(k,T):
    body=f'''import SunSweep

/-!
# Half-open moment intervals at length {k}

Each predicate records the certified congruence classes needed from
one local computation. The entries have the original row order, with
empty rows omitted. No claim about local attainability is made here.
-/

namespace SunBands

def Band (k T P R S : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ b ∈ xs, SunRows.Run k T (S*P) (S*R+b.1) (S*R+b.2)

'''
    raw=rows(f'short{k}')
    for i,(P,S,R,bs) in sorted(raw.items()):
        assert P==2520 and T%(P*S)==0
        if k!=14:continue
        tag=f'{k}_{i}'
        pairs=',\n  '.join(','.join(f'({a},{b})'for a,b in bs[j:j+5])for j in range(0,len(bs),5))
        body+=f'''def bands{tag} : List (ℕ × ℕ) := [
  {pairs}]

def Valid{tag} : Prop := Band {k} {T} {P} {R} {S} bands{tag}

'''
    if k!=14:
        body=f"""import SunBands14

/-! Selected half-open intervals for the length {k} period. -/

namespace SunBands

"""
    need=json.loads(Path(f'needed{k}.json').read_text())
    for i in sorted(map(int,need)):
        P,S,R,orig=raw[i]
        bs=list(map(tuple,need[str(i)]))
        assert all(b in orig for b in bs)
        tag=f'{k}_{i}'
        pairs=', '.join(f'({a},{b})'for a,b in bs)
        body+=f"""def needed{tag} : List (ℕ × ℕ) := [{pairs}]

def Needed{tag} : Prop := Band {k} {T} {P} {R} {S} needed{tag}

"""
    Path(f'SunBands{k}.lean').write_text(body+'end SunBands\n')
    print(k,len(raw),sum(len(bs)for _,_,_,bs in raw.values()))

if __name__=='__main__':
    import sys,math
    k=int(sys.argv[1]) if len(sys.argv)>1 else 14
    T=math.lcm(*(P*S for P,S,_,_ in rows(f'short{k}').values()))
    generate(k,T)
