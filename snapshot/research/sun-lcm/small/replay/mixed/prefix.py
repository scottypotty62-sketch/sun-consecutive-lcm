#!/usr/bin/env python3
"""Direct sumset calculation for the initial interval, with exact Python integers."""
from math import factorial, lcm

def prefix(k,powers,tail):
    F=factorial(k)
    if lcm(*powers)!=F:
        raise RuntimeError('Incorrect prime powers')
    remaining=k-len(powers)
    constant=sum(powers)
    bits=1<<constant
    base=1
    for j in range(remaining):
        following=0
        for d in [1]+[base*i for i in range(1,k-j+1)]:
            if F%d:
                raise RuntimeError('Nondivisor')
            following |= bits<<d
        base*=k-j
        bits=following
    first=constant+remaining
    last=bits.bit_length()-1
    if first>2**k-2 or last+1<tail or bits != ((1<<(last+1))-1)^((1<<first)-1):
        raise RuntimeError('Gap in the prefix or between prefix and tail')
    print('k =',k,'all sums',first,'through',last,'with LCM',F,'tail starts',tail)

if __name__=='__main__':
    prefix(10,[256,81,25,7],68040)
    prefix(11,[256,81,25,7,11],324000)
    prefix(12,[1024,243,25,7,11],3960000)
