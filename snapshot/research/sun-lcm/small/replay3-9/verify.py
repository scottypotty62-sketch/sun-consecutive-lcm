"""Exact interval check at 3 through 9. Python 3.10+, standard library only."""
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def divisors_up_to(a, bound):
    return [x for x in range(1, bound + 1) if a % x == 0]


# Start modulus and admissible slopes. The last two rows use the previously
# established scales from the project proofs attributed to dzako.
DATA = {
    3: (12, divisors_up_to(120, 10)),
    4: (12, divisors_up_to(72, 18)),
    5: (12, divisors_up_to(240, 24)),
    6: (60, divisors_up_to(60, 60)),
    7: (60, divisors_up_to(120, 120)),
    8: (120, [720]),
    9: (60, [1575]),
}


def part(n, p):
    power = 1
    while n % p == 0:
        power *= p
        n //= p
    return power


def menus(k, P, R, cap):
    # Each gcd is a divisor of the corresponding factor in every block.
    units = [gcd(P, R+i) for i in range(k)]
    known = prod(units)
    A = [factorial(i)*factorial(k-1-i) for i in range(k)]
    mandatory = [1]*k
    for p in range(2, k):
        if any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        largest = max(part(x, p) for x in units)
        for i in range(k):
            if units[i] % largest == 0:
                mandatory[i] *= part(A[i], p)
    out = []
    for i in range(k):
        upper = lcm(A[i], known//units[i]) if k <= 7 else A[i]
        options = [x for x in divisors_up_to(upper, cap) if x % mandatory[i] == 0]
        if not options:
            return None
        out.append(options)
    return tuple(tuple(x) for x in out)


def moments(rows, low, high):
    # At each coefficient sum store the set of first moments as a bitset.
    dp = {0: 1}
    order = sorted(range(len(rows)), key=lambda i: len(rows[i]))
    for step, i in enumerate(order):
        left = order[step+1:]
        lower = low - sum(rows[h][-1] for h in left)
        upper = high - sum(rows[h][0] for h in left)
        after = {}
        for mass, bits in dp.items():
            for x in rows[i]:
                total = mass+x
                if total > upper:
                    break
                if total >= lower:
                    after[total] = after.get(total, 0) | (bits << (i*x))
        dp = after
    return dp


def finite_check(k, stop):
    # Directly check the short interval beginning at N(k). This also handles
    # the two cases where our largest slope needs targets above k!.
    M = factorial(k)
    N = k + sum(part(M, p)-1 for p in range(2, k+1)
                if all(p % j for j in range(2, p)))
    assert N <= (1 << k)-2
    if stop <= M:
        return N
    missing = set(range(N, stop))
    for r in range(1, stop):
        W = prod(range(r, r+k))
        values = divisors_up_to(W, stop-1)
        for x in product(values, repeat=k):
            n = sum(x)
            if n in missing and lcm(*x) == W:
                missing.remove(n)
        if not missing:
            print('Direct check', k, N, 'through', stop-1, 'r at most', r)
            break
    assert not missing, sorted(missing)
    return N


def check(k, P, slopes):
    slopes = sorted(s for s in slopes if s >= k)
    C, cap = lcm(*slopes), max(slopes)
    start = (k-1)*cap
    N = finite_check(k, start)
    hit = bytearray(P*C)
    memo = {}
    for R in range(P):
        rows = menus(k, P, R, cap)
        if rows is None:
            continue
        if rows not in memo:
            memo[rows] = moments(rows, min(slopes), cap)
        dp = memo[rows]
        for S in slopes:
            bits = dp.get(S, 0)
            while bits:
                term = bits & -bits
                Z = term.bit_length()-1
                assert 0 < Z < (k-1)*S
                a = (R*S+Z) % (P*S)
                for i in range(a, P*C, P*S):
                    hit[i] = 1
                bits ^= term
    assert all(hit), (k, hit.count(0), hit.index(0))
    print('k', k, 'minimum', N, 'P', P, 'C', C, 'tail from', start,
          'all', len(hit), 'residues covered', flush=True)


if __name__ == '__main__':
    for length in sorted(DATA):
        check(length, *DATA[length])
    print('PASS 3 through 9')
