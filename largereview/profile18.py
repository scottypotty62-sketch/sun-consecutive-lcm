"""Construct separate full and single-owner divisor profiles at length eighteen."""
import json
import profile_gen as p
from math import gcd,factorial as fact,lcm

def exact(F):
    ds=p.make_divisors(F)
    a=[1<<23]*(F.bit_length()-1)
    for u,v in zip(ds,ds[1:]):
        x=u//(v-u)
        for j in range(u.bit_length()-1,min(len(a),(v-1).bit_length())):
            a[j]=min(x,a[j])
    return a
G=gcd(fact(17),fact(18)//lcm(*range(1,10)))
mods=[G,5*(G//17),7*(G//17)]
assert all(any(lcm(G//17,fact(i)*fact(17-i))%F==0 for F in mods[1:])for i in range(1,17) if i not in (4,13))
full=exact(G)
weak=list(map(min,zip(*map(exact,mods))))
p.W[-5]=2
p.grids=lambda k:([G],dict(enumerate(full)))
p.process(18)
order=p.Path('work18.list').read_text().split()
for name in order:
    f=p.Path(name+'.lean')
    a=f.read_text()
    for key in ['SunMatrix18','SunSectors18','fields18','sector18_','matrix18_','cert18']:
        a=a.replace(key,key+'full')
    p.Path(name.replace('18','18full')+'.lean').write_text(a)
fullnames=[m.replace('18','18full')for m in order]
p.grids=lambda k:(mods,dict(enumerate(weak)))
p.process(18)
main=p.Path("SunFields18.lean")
main.write_text('import SunFields18full\n'+main.read_text())
fn=p.Path('work18.list')
fn.write_text(' '.join(fullnames)+' '+fn.read_text())
p.Path('needs18.json').write_text(json.dumps({'18':dict(enumerate(weak)),'18full':dict(enumerate(full))},separators=(',',':'))+'\n')
