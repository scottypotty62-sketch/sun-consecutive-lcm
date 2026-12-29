# Sums whose least common multiple is a consecutive product

For k equal to 10, 11 or 12, write S(k) for the possible sums of k positive integers whose least common multiple equals the product of k consecutive positive integers. The certificates yield

* S(10) consists of all integers at least 375.
* S(11) consists of all integers at least 386.
* S(12) consists of all integers at least 1317.

All three thresholds lie below 2^k − 2. The argument concerns Zhi-Wei Sun’s two LCM questions for these particular lengths. The product variant and the conjecture for unrestricted k are separate.

## The first sums

Write F = k! and associate with each prime p ≤ k the full prime power q dividing F. Every product of k consecutive positive integers is divisible by F by the binomial coefficient identity. For an admissible sum, assign each q to one summand divisible by q. Each summand is at least the product of its assigned powers because these are pairwise coprime. This product is at least 1 plus the sum of their individual increments q − 1, by expanding the product of 1 + (q − 1). Thus every sum is at least

    N = k + ∑ (q − 1).

Equality is attained by taking the powers once and filling the remaining positions with ones. Their LCM is F, so the consecutive block starts at 1.

Leave those powers fixed. There are six remaining positions for k = 10 or 11 and seven for k = 12. Put B_j = k!/(k − j)!. In the j-th remaining position, numbered starting at j = 0, allow 1 and B_j times any integer from 1 through k − j. All choices divide F. The possible increments from 1 start at zero, have gaps at most B_j, and end at B_(j+1) − 1. If the previous increments fill an interval from zero to at least B_j − 1, the translated intervals therefore touch or overlap. The induction starts with zero since B_0 = 1. It ends at the following exact inclusive endpoints.

| k | Fixed powers | N | Last sum covered |
|---|---|---:|---:|
| 10 | 256, 81, 25, 7 | 375 | 187669 |
| 11 | 256, 81, 25, 7, 11 | 386 | 397491 |
| 12 | 1024, 243, 25, 7, 11 | 1317 | 4766654 |

## A single certified progression

For positions i = 0 through k − 1 put A_i = i! (k − 1 − i)!. Fix a start class R modulo P and positive integers c_i dividing A_i. For every prime p < k put H_p equal to the largest power of p at most k. Require that whenever r ≡ R modulo P and H_p divides r+i, then p does not divide A_i/c_i. This is a finite check. For each p the condition on r repeats with period lcm(P,H_p), which divides lcm(P,1,2,…,k). The verifier enumerates all positive representatives through the latter period.

Fix a positive r in the class and put x_i = c_i(r+i). Each x_i divides the consecutive product. Indeed the i factors to the left of r+i have product divisible by i!, and the remaining factors to the right have product divisible by (k − 1 − i)!.

For any prime p choose an index i at which the p-adic valuation of r+i is maximal, say h. For j distinct from i, the valuation of j−i is at most h. If it were larger, p^(h+1) would be at most |j−i| < k, so one of the k consecutive terms would be divisible by p^(h+1), contradicting maximality. If the valuation of j−i is smaller than h it equals that of r+j by subtraction. If it is h then that of r+j is at least h and hence exactly h by maximality. Thus the valuations of all other terms sum to the valuation of A_i.

For p < k the interval contains a multiple of H_p, so H_p divides the maximizing term r+i. Our condition ensures that c_i carries the full p-part of A_i. For p ≥ k the p-part is 1. Consequently x_i contains the full p-part of the consecutive product in either case. This proves equality of the LCM with that product.

## Covering all sums

Let S = ∑ c_i and T = ∑ i c_i. For n ≥ (k − 1)S in the class SR + T modulo SP, the integer r = (n − T)/S is positive since T < (k − 1)S. Its class is R modulo P and the sum of the x_i is n.

The two files generated and checked by `fixed/run.sh` contain a row of this kind for every residue in the table. The tail overlaps the initial interval in each case.

| k | S | P | Checked residues SP | Tail begins |
|---|---:|---:|---:|---:|
| 10 | 7560 | 60 | 453600 | 68040 |
| 11 | 32400 | 60 | 1944000 | 324000 |


## Five slopes for k = 12

Set P = 120, M = 1080000 and L = PM = 129600000. Use slopes

    S ∈ {360000, 270000, 216000, 180000, 135000}.

Each S divides M. A verified tuple at slope S therefore covers precisely the residues z, z + PS, z + 2PS, … below L, where z is the least nonnegative residue of SR + T modulo PS. Each instance covers all sums in those classes from 11 × 360000 = 3960000 onwards. The calculation checks 50614936 such progressions and verifies that their union covers every one of the L residues. The initial interval overlaps this tail.

The search uses two trial factors q, first 168 and then 126. Seven slots have multipliers constrained to be multiples of q. A dynamic program stores the possible pairs consisting of the sum and first moment of the quotients. For each choice on the other five slots it looks up the complementary sum and tests which moments reach still-uncovered classes. It traces each successful pair back to actual positive multipliers before giving the tuple to the arithmetic checker. None of the combinatorial pruning is needed to justify acceptance.

The arithmetic checker also directly tests one representative per progression. The smallest n in that progression with n ≥ 3960000 satisfies n < 3960000 + 120S. Hence r < 3960000/135000 + 120 < 150, and all twelve factors are at most 160. Their product is at most 160^12 < 2^128. The divisor checks already guarantee that every intermediate LCM divides this product. This justifies the fixed-width calculation. For k = 10 and 11 the analogous direct tests use arbitrary-precision integers.

Direct LCM checks at individual sums are supplementary. The prime tests and the progression argument prove the infinite extension. In particular, the computation does not assume that all sufficiently large finite samples imply an infinite result.

See [sources.md](sources.md) for attribution and prior work.
