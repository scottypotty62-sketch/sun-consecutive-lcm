"""Construct the two small-length dyadic grids at length 20."""
import json
import profile_gen as p
from math import gcd,factorial as fact,lcm
def grids(k):
    assert k==20
    G=gcd(fact(19),fact(20)//lcm(*range(1,11)))
    fs=[G*r for r in [3,7]]
    assert all(any(lcm(G,fact(i)*fact(19-i))%F==0 for F in fs)for i in range(20))
    pp={int(j):v for j,v in json.loads(p.Path('needs20.json').read_text())['20'].items()}
    return fs,pp
p.grids=grids
p.W[-3]=2
p.process(20)
