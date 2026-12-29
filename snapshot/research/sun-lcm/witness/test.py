"""Regression checks for solve.py. The full coverage checks are in small/."""
from contextlib import redirect_stdout
from io import StringIO
from math import factorial, gcd
from pathlib import Path
import argparse

from solve import solve


def minimum(k):
    rest = factorial(k)
    total = k
    for p in range(2, k+1):
        power = 1
        while rest % p == 0:
            rest //= p
            power *= p
        total += power-1
    return total


def check(k, n, root):
    output = StringIO()
    with redirect_stdout(output):
        r, terms = solve(k, n, root)
    if output.getvalue() or type(terms) is not tuple or len(terms) != k:
        raise ArithmeticError('Unexpected interface')
    if not r > 0 or min(terms) < 1 or sum(terms) != n:
        raise ArithmeticError('Invalid sum')
    product = multiple = 1
    for i, term in enumerate(terms):
        product *= r+i
        multiple = multiple // gcd(multiple, term) * term
    if product != multiple:
        raise ArithmeticError('LCM mismatch')


def test(root):
    for k, n in ((2, 99), (23, factorial(23)), (3, 5), (20, factorial(20)-1)):
        try:
            solve(k, n, root)
        except ValueError:
            continue
        raise ArithmeticError('Invalid input accepted')
    print('Invalid inputs rejected')
    count = 0
    for k in range(3, 23):
        first = factorial(k)
        cases = [first, first+minimum(k), 10**80+120313*k]
        if k == 3:
            cases.extend(range(7, 21))
        elif k == 4:
            cases.extend(range(25, 55))
        for n in sorted(set(cases)):
            check(k, n, root)
            count += 1
        print(f'length {k} passed {len(set(cases))} sums', flush=True)
    print(f'PASS {count} positive sums with direct LCM checks')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, help='release folder or small subdirectory')
    test(parser.parse_args().root)
