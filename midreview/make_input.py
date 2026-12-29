from enumerate import candidates,fac
from math import prod
profiles=sorted(set(F for k in range(23,50) for F in candidates(k)))
if __name__=='__main__':
    for F in profiles: print(F)
