# Explicit tail for Sun’s LCM question

Read Sections 5 through 11 of the companion preprint. The construction covers every length k ≥ 50 and every target sum at least k!. The initial interval and minimum are proved separately. These calculations use integer bounds on an arbitrary input sum.

## Recommended checks

Use Python 3.10 or later, with assertions enabled. Run in this directory.

~~~sh
python3 check.py
python3 check_large.py
~~~

The first command checks the entire finite length range from 50 through 4,095 using 105 divisor certificates in nets.json. Both the factor choices and the resulting precision are verified. The two-element rows store the exponent and ordered numerator-denominator pairs for the ratio test. All other rows store the precision X, bin exponent for the optional C++ verifier, two cutoffs and a flat list of odd bases with their exponents for the cyclic test. The Python code sorts normalized divisors exactly. It then verifies the site counts, correction radices, admissible errors and cap updates until the stopping inequality holds. Use --trace for a long record of every step.

The second command checks the short prime-count and threshold ranges, the three lists of ratios for lengths 4,096 through 32,767 and numerical estimates in the infinite argument. The proofs of the estimates for unbounded k are in the manuscript. No floating-point test is used as evidence.

## Alternative cyclic gap calculation

On 64-bit Linux with GCC and GMP development headers, run

~~~sh
g++ -std=c++17 -O3 check_gaps.cpp -o /tmp/sun-gap-replay -lgmpxx -lgmp
python3 check.py --binary /tmp/sun-gap-replay
~~~

This mode uses the same parameter checks and an independent interval calculation for cyclic divisor gaps. Every normalized factor is truncated down after 61 binary places, to an integer below 2⁶² after rescaling. The product of two such integers is a lower bound with error strictly below 2⁶³ because the two omitted parts are each less than one. If adding the full error bound crosses a 31-bit boundary, the product is discarded. Each retained point is therefore in its certified bin, including the exponent. The algorithm groups bins, bounds both internal gaps and gaps between successive occupied groups by their extreme endpoints, and checks the wraparound gap. Discarding divisors can only make a gap test more conservative. The complete logs for the two modes are python.log and fast.log. The latter is optional.
