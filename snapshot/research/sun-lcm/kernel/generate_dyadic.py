"""Regenerate DyadicNets.lean. The Lean kernel checks all supplied data."""
from pathlib import Path
import json,math,sys,textwrap
HERE=Path(__file__).resolve().parent

def block(a):
    return '[\n    '+textwrap.fill(', '.join(map(str,a)),width=93,subsequent_indent='    ')+']'

def chunks(n,d):
    # Greedy certificate. At each stage select the largest divisor of
    # the remaining budget which divides an unused factorial factor.
    seq=[]
    avail=set(range(2,n+1))
    while d>1:
        g,x=max((math.gcd(x,d),x)for x in avail)
        if g==1:raise ValueError('budget did not fit')
        seq.append(x);avail.remove(x);d//=g
    return sorted(seq,reverse=True)

def gen(source):
    s=(HERE/'DyadicBody.src').read_text()
    d=json.loads(source.read_text())
    for K in [4096,8192,16384]:
        t=K.bit_length()
        e,xs=d[str(K)]
        assert e==4*t
        ys=chunks((K-1)//2,math.prod(x*x*(x*x-1) for x in xs)*2**t)
        print(K,len(xs),len(ys))
        s+=f"""def xs{K} : List ℕ := {block(xs[::-1])}

def ys{K} : List ℕ := {block(ys)}

theorem block{K} : Certified {K} {t} xs{K} :=
  certify (ys := ys{K}) (by decide +kernel)

#print axioms SunDyadic.block{K}

"""
    (HERE/'DyadicNets.lean').write_text(s+'end SunDyadic\n')
if __name__=='__main__':gen(Path(sys.argv[1])if len(sys.argv)>1 else HERE.parent/'tail/dyadic.json')
