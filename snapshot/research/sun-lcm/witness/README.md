# Construct one LCM witness

For any length from 3 through 22 and integer n at least k!, this optional tool returns a positive start r and k positive integers with sum n. Their least common multiple equals the product of the k consecutive integers beginning at r.

Use Python 3.10 or newer. No external dependencies, compiler, network or generated tables are required. For lengths 13 through 22 keep the distributed [small](../small/) directory alongside this one. Run from the release root.

~~~sh
python3 witness/solve.py 8 40320
~~~

~~~json
{"k": 8, "n": 40320, "start": 52, "terms": [7280, 636, 810, 7920, 8064, 684, 58, 14868]}
~~~

To supply a different table path, append the option `--root /path/to/release` or `--root /path/to/release/small`. The output uses JSON integers. For large inputs, use a reader that preserves integer precision. Python's normal command-line limits on decimal conversion still apply. The function accepts Python integers directly.

~~~python
from math import lcm, prod
from witness.solve import solve

k, n = 21, 10**80 + 1
r, terms = solve(k, n)
assert len(terms) == k and min(terms) > 0 and sum(terms) == n
assert r > 0 and lcm(*terms) == prod(range(r, r+k))
~~~

`solve(k, n, root=None)` is quiet and returns a pair consisting of an integer and a tuple of integers. Pass the optional path as in the command-line example. Out-of-range inputs raise `ValueError`. This tool covers the factorial tail only. For the smaller sums covered by the paper, use its initial-interval construction.

## Recovery method

For a choice of positive multipliers cᵢ write S = ∑ cᵢ and Z = ∑ i cᵢ, starting at index zero. The candidate sum is r S + Z. A start class R modulo P fixes Z modulo P S for the requested n. We only need moments between zero and (k−1)S, both endpoints excluded.

The code stores attainable moments as sets of bits. It traces one successful moment backwards through the choices of multipliers to recover the actual terms. Reversing a list of multipliers changes its moment to (k−1)S − Z. Both orientations are searched where the cover uses reflection.

- For lengths 3 through 9 the code rebuilds a single group with the parameters of [the short check](../small/replay3-9/). A few small sums at lengths 3 and 4 use a direct search over divisors.
- At 10 and 11, the outer multipliers contain a factor of 7. The code enumerates central positions and traces the other group after scaling by 7. At 12 it uses the five unscaled sites of [the mixed computation](../small/replay/mixed/cover12.cpp). An integer approximation used only for site selection was compared against the reference search for all 600 combinations of orientation representatives, slopes and scales.
- At 13 the code reads [plan.tsv](../small/replay13/plan.tsv) and recovers one central choice and two scaled groups.
- At 14 through 22 the code scans the relevant distributed rows, including the numbered continuation files at 21. Given a compatible start, it solves the single moment equation for up to three groups and traces just those groups. It can also find moments that a cover omitted to compress its interval list.

Every returned result is checked by direct addition, multiplication and least common multiple. The solver checks one input at a time. The [complete replays](../small/) establish coverage.

## Regression tests

Run `python3 -B witness/test.py` from the release root. The tests cover k!, k! + N(k), and an 81-digit example at each length. They also cover the direct-search ranges within the domain and check invalid inputs. A separate arithmetic loop uses greatest common divisors to recheck each result. See [test.log](test.log).
