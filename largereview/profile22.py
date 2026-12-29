"""Construct the three small-length dyadic grids at length 22."""
import json
import profile_gen as p
from math import gcd,factorial as fact,lcm
def grids(k):
    assert k==22
    G=gcd(fact(21),fact(22)//lcm(*range(1,12)))
    fs=[G*r for r in [2,7,15]]
    assert all(any(lcm(G,fact(i)*fact(21-i))%F==0 for F in fs)for i in range(22))
    pp={int(j):v for j,v in json.loads(p.Path('needs22.json').read_text())['22'].items()}
    return fs,pp
p.grids=grids
p.W[-1]=2
p.process(22)
