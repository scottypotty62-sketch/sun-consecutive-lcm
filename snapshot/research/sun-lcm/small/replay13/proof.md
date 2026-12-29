# Consecutive-product LCM sums with thirteen terms

Let S(13) denote the set of sums of 13 positive integers whose least common multiple equals r(r + 1)⋯(r + 12) for a positive integer r. The fixed-length conclusion is that S(13) contains exactly the integers from 1330 onwards. In particular 2^13 − 2 = 8190 exceeds the threshold.

## Minimum and initial sums

Every consecutive product is divisible by 13! by the binomial coefficient identity. The full prime powers in 13! are 1024, 243, 25, 7, 11 and 13. For each power choose one summand divisible by it. Because the powers are coprime in pairs, each summand is at least the product of the powers assigned to it. That product is at least 1 plus the sum of the powers’ increments above 1. This follows by expanding the product. Adding these inequalities gives the lower bound 1330. The six powers and seven ones attain it with r = 1.

Keep the six powers and replace the other seven terms by positive divisors of 13!. Assume the increments so far fill every integer from zero through A. If a list of divisors starts at 1, ends at d and has every successive gap at most A + 1, then choosing the next term from this list extends the interval through A + d − 1. Indeed, the translates of the old interval overlap or are consecutive.

For each of the seven positions, the script `prefix13.py` scans the sorted list of all divisors from 1 until just before the first excessive gap. It finds 1584 divisors and the following endpoints.

| Position | Last allowed divisor d | New A |
|---:|---:|---:|
| 1 | 16 | 15 |
| 2 | 675 | 689 |
| 3 | 46800 | 47488 |
| 4 | 2779920 | 2827407 |
| 5 | 64864800 | 67692206 |
| 6 | 622702080 | 690394285 |
| 7 | 2075673600 | 2766067884 |

Thus the initial interval runs from 1330 through 2766069214. It more than suffices to reach the tail at 155520000.

## Progressions

For i from 0 through 12 put A_i = i!(12 − i)!. Choose a start residue R modulo 120 and positive multipliers c_i dividing A_i. For each prime p < 13, let H be the largest power of p at most 13. Require that if r ≡ R modulo 120 and H divides r+i, then p does not divide A_i/c_i. For each index and prime this test is periodic in r with period dividing lcm(120, 1, …, 13) = 360360. The program enumerates all start representatives in that range when it computes the required divisors.

For any positive integer r in the class put x_i = c_i(r+i). Each x_i divides the consecutive product because the i terms to the left have product divisible by i!, and the 12−i terms to the right have product divisible by (12−i)!.

Fix a prime p and choose an i maximizing the p-adic valuation of r+i. Let h denote that maximum. For j distinct from i, the valuation of the difference j−i is at most h since otherwise p^(h+1) ≤ |j−i| ≤ 12 and the block would contain a multiple of p^(h+1). If the difference has valuation below h, r+j has that same valuation. If the difference has valuation h, the valuation of r+j is at least h, hence equal to h by maximality. The sum of all valuations except at i therefore equals the valuation of A_i.

If p < 13, some term in the block is a multiple of H. The maximizing term is such a multiple. The divisibility test ensures that c_i supplies exactly the p-part of A_i. For p ≥ 13, the p-part of A_i is already 1. Thus x_i supplies the full p-part of the consecutive product. This proves the claimed LCM for every positive start in the class.

Write S = ∑ c_i and T = ∑ i c_i. For any n ≥ 12S in the class SR + T modulo 120S we have r = (n − T)/S a positive integer in the start class since T < 12S. The x_i then sum to n.

## The finite check

Take M = 12960000. The twelve slopes used are

    720000, 810000, 864000, 1080000, 1296000, 1440000,
    1620000, 2160000, 2592000, 3240000, 4320000, 12960000.

Each divides M. Each verified tuple covers every residue congruent to SR + T modulo 120S in the common period 120M. For n at least 12M = 155520000 the preceding construction applies to all of them. The checker stores one bit per residue in this common period and marks only the classes covered by individually verified tuples.

The search uses the following observation to propose tuples. All A_i other than A_6 contain a factor 7. The prime condition forces a factor 7 in all c_i other than c_6, because 120 is coprime to 7. Thus c_6 must be congruent to S modulo 7. The algorithm picks that coefficient separately. It restricts some other positions to multiples of 7q and the rest to multiples of 7, with q and the positions taken from the search plan. Within each group it normalizes the permitted coefficient increments by their common factor. A dynamic program stores attainable sums and first moments, joins the complementary sums and traces back each new residue to explicit integers c_i. Neither the search restrictions nor the completeness of the dynamic program is needed for the correctness of any accepted progression.

As a cross-check, the checker computes the actual LCM for the first sum n in each progression at or above 12M. Here n < 12M + 120S, so r < 12M/720000 + 120 = 336. Every factor is at most 347 and 347^13 fits in 128 bits. The previous divisor checks ensure that all intermediate LCMs divide this product.

The test of every bit succeeds. Together with the initial interval and lower bound, this yields the fixed-length conclusion.

## Prior work

[Zhi-Wei Sun](https://mathoverflow.net/questions/507228) posed the questions. [Yizhi Jiao](https://github.com/lefttosolve2/open-math-agents/pull/130710) gave the minimum and progression constructions. [Sunidhi Ashtekar](https://github.com/lefttosolve2/open-math-agents/pull/221809) and [dzako](https://github.com/lefttosolve2/open-math-agents/pull/299883) gave earlier factorial intervals. The latter also supplies fixed-length proofs using periodic divisibility masks. [xup5](https://github.com/lefttosolve2/open-math-agents/pull/230227) developed the maximal-valuation principle. [yxchen-leo](https://github.com/lefttosolve2/open-math-agents/pull/303083) and [para1lel](https://github.com/lefttosolve2/open-math-agents/pull/318012) developed local lifting and finite checks including reflection through length 9. [Falcury](https://github.com/lefttosolve2/open-math-agents/pull/300515) reports external cyclic-cover checks through 10. [moussan](https://github.com/lefttosolve2/open-math-agents/pull/343151) considers mixed strides in a common period.

[xup5’s board note 2411263](https://lefttosolve.com/api/desk/board?problem=mo-507228.R1.H1) reports computations for one component through 13. A second component was reported fully checked through 10 with a sample at 11. On the same board, notes 2736937 and 2736946 describe a proposed asymptotic proof for sufficiently large k without an explicit small cutoff. We found no earlier proof covering every sum at length 13 in the sources reviewed through 29 December 2026 UTC. This review cannot establish priority.
