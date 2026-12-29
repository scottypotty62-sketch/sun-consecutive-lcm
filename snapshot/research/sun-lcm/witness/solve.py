"""Recover a single concrete witness from the companion progression covers.

Public entry point: solve(k, n, root=None) -> (start, tuple_of_summands).
Requires 3 <= k <= 22 and n >= k!. Python 3.10+ standard library.
The search proposes terms. The last tests use only their sum and lcm.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod
from pathlib import Path

# First seven lengths use the menus and periods from small/replay3-9.
SHORT = {
    3: (12, 120, 10),
    4: (12, 72, 18),
    5: (12, 240, 24),
    6: (60, 60, 60),
    7: (60, 120, 120),
    8: (120, 720, 720),
    9: (60, 1575, 1575),
}


@lru_cache(None)
def _facts(k):
    caps = tuple(factorial(i)*factorial(k-1-i) for i in range(k))
    powers = []
    for p in range(2, k):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        high = p
        while high*p <= k:
            high *= p
        full = []
        for value in caps:
            w = 1
            while value % (w*p) == 0:
                w *= p
            full.append(w)
        powers.append((p, high, full))
    return caps, powers


def _slots(k, P, starts):
    """Each slot is (site, mandatory multiplier, upper divisor cap)."""
    caps, powers = _facts(k)
    required = [1]*k
    if k <= 7:
        u = [gcd(P, starts[0]+i) for i in range(k)]
        total = prod(u)
        broad = [lcm(A, total//d) for A, d in zip(caps, u)]
        for p, high, full in powers:
            top = max(gcd(p**P.bit_length(), x) for x in u)
            for i in range(k):
                if u[i] % top == 0:
                    required[i] *= full[i]
        caps = broad
    else:
        for p, high, full in powers:
            step = gcd(P, high)
            places = {(-R) % step for R in starts}
            for j in places:
                for i in range(j, k, step):
                    required[i] *= full[i]
    return [(i, required[i], caps[i]) for i in range(k)]


def _offsets(n, S, P, k):
    """All possible start classes, ordered to test central moments first."""
    x = n % (S*P)
    q, a = divmod(x, S)
    candidates = [((q-j) % P, a+j*S) for j in range(k-1) if a+j*S > 0]
    return sorted(candidates, key=lambda item: abs(2*item[1]-(k-1)*S))


def _targets(n, k, P, R, S):
    """Try a listed progression in both directions, using bounded integers."""
    period = P*S
    value = n % period
    for rev in (False, True):
        first = ((-value if rev else value) - R*S) % period
        if 0 < first < (k-1)*S:
            yield rev, first


@lru_cache(2048)
def _divisors(value):
    small, large = [], []
    for t in range(1, isqrt(value)+1):
        if value % t == 0:
            small.append(t)
            if t*t != value:
                large.append(value//t)
    return tuple(small + large[::-1])


def _slot(i, base, cap, scale, budget):
    """Normalized increments x give the actual coefficients base + scale*x."""
    step = base//scale
    ratio = cap//base
    choices = tuple(step*j for j in range(1+budget//step) if ratio % (j+1) == 0)
    return (i, base, scale, choices)


class _Grid:
    """A lazy array of attainable moment sets indexed by prefix size and mass."""
    def __init__(self, slots):
        self.slots = sorted(slots, key=lambda v: len(v[3]))
        self.cache = [{0: 1}]
        self.limits = [0]
        for i, base, scale, choices in self.slots:
            self.cache.append({})
            self.limits.append(self.limits[-1]+choices[-1])

    def moments(self, mass, level=None):
        if level is None:
            level = len(self.slots)
        if mass < 0 or mass > self.limits[level]:
            return 0
        table = self.cache[level]
        hit = table.get(mass)
        if hit is not None:
            return hit
        i, _, _, choices = self.slots[level-1]
        bits = 0
        for x in choices:
            if x > mass:
                break
            bits |= self.moments(mass-x, level-1) << (i*x)
        table[mass] = bits
        return bits

    def recover(self, mass, moment, out):
        for level in range(len(self.slots)-1, -1, -1):
            i, base, scale, choices = self.slots[level]
            for x in choices:
                if x > mass or i*x > moment:
                    break
                if (self.moments(mass-x, level) >> (moment-i*x)) & 1:
                    out[i] = base + scale*x
                    mass -= x
                    moment -= i*x
                    break
            else:
                raise ArithmeticError("Inconsistent moment traceback")
        if mass or moment:
            raise ArithmeticError("Traceback did not reach the empty choice")


def _caps_ok(items, mass, moment):
    """Cheap continuous bounds can discard impossible target moments."""
    if mass < 0 or moment < 0:
        return False
    def extreme(order):
        left, result = mass, 0
        for i, _, _, choices in order:
            take = min(left, choices[-1])
            result += i*take
            left -= take
        return result if left == 0 else None
    ordered = sorted(items)
    low = extreme(ordered)
    return low is not None and low <= moment <= extreme(reversed(ordered))


def _pair(left, right, scale, goal):
    """Find x + scale*y = goal with x,y in two bitsets."""
    if not left or not right or goal < 0:
        return None
    start = max(0, goal-scale*(right.bit_length()-1))
    start += (goal-start) % scale
    for x in range(start, min(goal+1, left.bit_length()), scale):
        if (left >> x) & 1:
            y = (goal-x)//scale
            if (right >> y) & 1:
                return x, y
    return None


def _checked(k, n, r, terms):
    if r <= 0 or len(terms) != k or min(terms) <= 0 or sum(terms) != n:
        raise ArithmeticError("Generated terms failed the positive sum test")
    if lcm(*terms) != prod(range(r, r+k)):
        raise ArithmeticError("Generated terms failed the direct LCM test")
    return r, tuple(terms)


def _finish(k, n, c, reverse=False):
    if reverse:
        c = c[::-1]
    S = sum(c)
    Z = sum(i*x for i, x in enumerate(c))
    r = (n-Z)//S
    return _checked(k, n, r, [x*(r+i) for i, x in enumerate(c)])


def _small(k, n):
    P, C, maximum = SHORT[k]
    if n < (k-1)*maximum:
        for r in (1, 2):
            W = prod(range(r, r+k))
            values = [x for x in _divisors(W) if x <= n]
            for terms in product(values, repeat=k):
                if sum(terms) == n and lcm(*terms) == W:
                    return _checked(k, n, r, terms)
    slopes = [C] if k >= 8 else [d for d in range(k, maximum+1) if C % d == 0]
    for S in slopes:
        for R, Z in _offsets(n, S, P, k):
            slots = _slots(k, P, [R])
            t = S-sum(m for i, m, A in slots)
            goal = Z-sum(i*m for i, m, A in slots)
            if min(t, goal) < 0:
                continue
            rows = [_slot(i, m, A, 1, t) for i, m, A in slots]
            if not _caps_ok(rows, t, goal):
                continue
            grid = _Grid(rows)
            if (grid.moments(t) >> goal) & 1:
                c = [0]*k
                grid.recover(t, goal, c)
                return _finish(k, n, c)


def _centers(positions, S, Z, q):
    """Enumerate light coefficients, enforcing both congruences in the last pair."""
    ordered = sorted(positions, key=lambda row: len(row[1]))
    a, b = ordered[-2:]
    table = {}
    for u, v in product(a[1], b[1]):
        cost, weight = u+v, a[0]*u+b[0]*v
        table.setdefault((cost % q, weight % q), []).append((u, v, cost, weight))
    first = ordered[:-2]
    for head in product(*(row[1] for row in first)):
        total = S-sum(head)
        rest = Z-sum(row[0]*val for row, val in zip(first, head))
        if min(total, rest) < 0:
            continue
        for u, v, cost, weight in table.get((total % q, rest % q), ()):
            if cost <= total and weight <= rest:
                yield (total-cost)//q, (rest-weight)//q, zip(
                    (row[0] for row in ordered), head+(u,v))


@lru_cache(None)
def _discount(count):
    """Return floor(10^6 / count^0.3) by an exact integer comparison."""
    low, high = 0, 10**6+1
    while high-low > 1:
        mid = (low+high)//2
        if mid**10 * count**3 <= 10**60:
            low = mid
        else:
            high = mid
    return low


def _five(slots, S, q):
    """Match the five chosen sites of the length-12 search without floats."""
    def priority(row):
        i, need, cap = row
        base = lcm(need, q)
        if cap % base:
            return 1, 0, i
        all_count = len(_divisors(cap//need))
        scaled_count = len(_divisors(cap//base))
        delta = base-need
        score = (_discount(scaled_count)*all_count*S
                 + 10**6*(delta*200 + max(0, delta*2000-45*S)))
        return 0, score, i
    return {i for i, m, A in sorted(slots, key=priority, reverse=True)[:5]}


def _split(k, S, R, Z, q):
    P = 120 if k == 12 else 60
    slots = _slots(k, P, [R])
    if sum(x for i, x, A in slots) > S:
        return None
    small = _five(slots, S, q) if k == 12 else set(range(k-7, 7))
    light, heavy = [], []
    slope = S
    for i, d, A in slots:
        if i in small:
            lim = slope if k < 12 else max(1700, d)
            light.append((i, [d*t for t in _divisors(A//d) if d*t <= lim]))
        else:
            b = lcm(d, q)
            if A % b:
                return None
            S -= b
            Z -= i*b
            heavy.append((i, b, A))
    if any(not values for i, values in light):
        return None
    t = S-sum(values[0] for i, values in light)
    if min(t, Z) < 0:
        return None
    rows = [_slot(i, b, A, q, t//q) for i, b, A in heavy]
    grid = _Grid(rows)
    seen = set()
    for mass, moment, chosen in _centers(light, S, Z, q):
        if (mass, moment) in seen:
            continue
        seen.add((mass, moment))
        if _caps_ok(rows, mass, moment) and (grid.moments(mass) >> moment) & 1:
            c = [0]*k
            grid.recover(mass, moment, c)
            for i, x in chosen:
                c[i] = x
            return c


def _middle(k, n):
    if k < 12:
        S = 7560 if k == 10 else 32400
        for R, Z in _offsets(n, S, 60, k):
            c = _split(k, S, R, Z, 7)
            if c:
                return _finish(k, n, c)
    else:
        for q in (168, 126):
            for S in (360000, 270000, 216000, 180000, 135000):
                for R, Z in _offsets(n, S, 120, k):
                    mirror = (-R-(k-1)) % 120
                    rev = R > mirror
                    T = (k-1)*S-Z if rev else Z
                    c = _split(k, S, min(R, mirror), T, q)
                    if c:
                        return _finish(k, n, c, rev)


def _thirteen(n, small):
    for line in (small/'replay13'/'plan.tsv').read_text(encoding='utf-8').splitlines():
        S, R, q, mask, limit, _ = map(int, line.split())
        for rev, Z in _targets(n, 13, 120, R, S):
            center = []
            side = []
            budget, weight = S, Z
            for i, d, A in _slots(13, 120, [R]):
                if i == 6:
                    center = [x for x in _divisors(A) if x <= S and x%7 == S%7 and x%d == 0]
                else:
                    step = 7 if (mask >> i) & 1 else 7*q
                    b = lcm(step, d)
                    budget -= b
                    weight -= i*b
                    side.append((i, b, step, A))
            if not center or budget < center[0] or weight < 6*center[0]:
                continue
            if (weight-6*S) % 7:
                continue
            maxsum = (budget-center[0])//7
            U = _Grid([_slot(i,b,A,g,limit) for i,b,g,A in side if g == 7])
            V = _Grid([_slot(i,b,A,g,maxsum//q) for i,b,g,A in side if g > 7])
            for d in center:
                mass = (budget-d)//7
                target = (weight-6*d)//7
                if min(mass, target) < 0:
                    break
                for t in range(mass%q, min(mass, 2*limit)+1, q):
                    u = U.moments(t)
                    if not u:
                        continue
                    h = (mass-t)//q
                    choice = _pair(u, V.moments(h), q, target)
                    if choice is not None:
                        c = [0]*13
                        c[6] = d
                        U.recover(t, choice[0], c)
                        V.recover(h, choice[1], c)
                        return _finish(13, n, c, rev)


def _matching(k, n, small):
    """Yield candidate rows with a compatible starting class and signed moment."""
    table = small/('replay14-15' if k <= 15 else f'replay{k}')
    parts = [table/f'k{k}.tsv', *sorted(table.glob(f'k{k}-*.tsv'))]
    for part in parts:
        with part.open(encoding='utf-8') as stream:
            if part == parts[0]:
                length, modulus, C = map(int, next(stream).split())
                if length != k:
                    raise ValueError('Length in table does not match query')
                value = n % (modulus*C)
            for line in stream:
                row = tuple(map(int, line.split()))
                if k <= 18:
                    row = (modulus,) + row
                P, R, *_, S = row
                a, b = row[2:4] if k >= 21 else (0, 0)
                base = P // (11 if a else 1) // (13 if b else 1)
                for rev, Z in _targets(value, k, base, R, S):
                    signed = -value if rev else value
                    start = ((signed-Z)//S) % P
                    if a and not (a >> ((-start) % 11)) & 1:
                        continue
                    if b and not (b >> ((-start) % 13)) & 1:
                        continue
                    yield rev, Z, row


def _plan(k, Z, row):
    """Decode masks, lifts and group totals, dropping out-of-range moments."""
    if k < 21:
        P, R, q, low, j, S = row
        Q, mid, starts, pins = q, 0, [R], {}
    else:
        P, R, a, b, q, Q, low, mid, t, y, h, count, *extra, S = row
        if len(extra) != count*2:
            raise ValueError('Invalid extra-divisor count')
        pins = dict(zip(extra[::2], extra[1::2]))
        step = P // (11 if a else 1) // (13 if b else 1)
        starts = [r for r in range(R, P, step)
                  if (not a or a >> ((-r) % 11) & 1)
                  and (not b or b >> ((-r) % 13) & 1)]
    groups = [[], [], []]
    scales = (1, q, Q)
    B = W = 0
    for i, d, cap in _slots(k, P, starts):
        index = 0 if low >> i & 1 else 1 if mid >> i & 1 else 2
        m = lcm(scales[index], pins.get(i, d))
        B += m
        W += i*m
        groups[index].append((i, m, cap))
    if k < 21:
        t = (S-B) % q + j*q
        y = 0
        h = (S-B-t)//q
    masses = (t, y, h)
    if S != B+t+q*y+Q*h or min(masses) < 0:
        raise ValueError('Invalid group totals')
    target = Z-W
    lowest = highest = 0
    for group, scale, mass in zip(groups, scales, masses):
        if group:
            lowest += group[0][0]*scale*mass
            highest += group[-1][0]*scale*mass
    if lowest <= target <= highest:
        return groups, scales, masses, target


def _trace(k, plan):
    """Solve u + q*v + Q*w = target, then recover one path in each group."""
    groups, scales, masses, target = plan
    _, q, Q = scales
    t, y, h = masses
    U, V, H = [_Grid([_slot(i, m, cap, scale, mass) for i, m, cap in group])
               for group, scale, mass in zip(groups, scales, masses)]
    left = U.moments(t)
    for u in range(target % q, min(left.bit_length(), target+1), q):
        if (left >> u) & 1:
            pair = _pair(V.moments(y), H.moments(h), Q//q, (target-u)//q)
            if pair is not None:
                c = [0]*k
                U.recover(t, u, c)
                V.recover(y, pair[0], c)
                H.recover(h, pair[1], c)
                return c


def _large(k, n, small):
    candidates = []
    for rev, Z, row in _matching(k, n, small):
        plan = _plan(k, Z, row)
        if plan is None:
            continue
        _, _, masses, _ = plan
        # Try short tables first. This order only affects running time.
        score = sum(m*m for m in masses)
        candidates.append((score, rev, plan))
    for _, rev, plan in sorted(candidates, key=lambda item: item[0]):
        c = _trace(k, plan)
        if c:
            return _finish(k, n, c, rev)


def solve(k: int, n: int, root=None) -> tuple[int, tuple[int, ...]]:
    """Return (r, terms) with positive r, sum(terms)=n, lcm(terms)=r × … × (r+k−1).

    For k >= 13 the bundled tables are required. Pass the path to the
    release directory or to its small/ subdirectory if stored elsewhere.
    """
    if type(k) is not int or type(n) is not int:
        raise TypeError('k and n must be integers')
    if not 3 <= k <= 22 or n < factorial(k):
        raise ValueError('Expected 3 <= k <= 22 and n >= k!')
    if k <= 9:
        result = _small(k, n)
    elif k <= 12:
        result = _middle(k, n)
    else:
        folder = Path(root) if root is not None else Path(__file__).resolve().parent.parent
        small = folder/'small' if (folder/'small').is_dir() else folder
        result = _thirteen(n, small) if k == 13 else _large(k, n, small)
    if result is None:
        raise ArithmeticError('No witness found. Check the supplied cover data.')
    return result


def main():
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('n', type=int)
    parser.add_argument('--root', help='release folder or its small subdirectory')
    args = parser.parse_args()
    try:
        r, terms = solve(args.k, args.n, args.root)
        print(json.dumps(dict(k=args.k, n=args.n, start=r, terms=terms)))
    except (OSError, ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
