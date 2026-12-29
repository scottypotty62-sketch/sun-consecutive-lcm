"""Construct the single dyadic grid at length 21."""
import json
import profile_gen as p
from math import gcd,factorial as fact,lcm
def grids(k):
    assert k==21
    G=gcd(fact(20),fact(21)//lcm(*range(1,11)))
    fs=[G]
    assert all(any(lcm(G,fact(i)*fact(20-i))%F==0 for F in fs)for i in range(21))
    pp={int(j):v for j,v in json.loads(p.Path('needs21.json').read_text())['21'].items()}
    return fs,pp
p.grids=grids
p.W[-2]=2
p.process(21)
