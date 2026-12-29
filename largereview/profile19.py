"""Construct the two small-length dyadic grids at length 19."""
import json
import profile_gen as p
from math import gcd,factorial as fact,lcm
def grids(k):
    assert k==19
    G=gcd(fact(18),fact(19)//lcm(*range(1,10)))
    fs=[G*r for r in [5,14]]
    assert all(any(lcm(G,fact(i)*fact(18-i))%F==0 for F in fs)for i in range(19))
    pp={int(j):v for j,v in json.loads(p.Path('needs19.json').read_text())['19'].items()}
    return fs,pp
p.grids=grids
p.W[-4]=2
p.process(19)
