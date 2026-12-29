# Consecutive-product LCM sums with 22 terms

Let S(k) consist of the sums of k positive integers whose least common multiple equals the product of k consecutive positive integers. For k = 22, the set consists of exactly the integers at least 545123. In particular, the threshold is below 2^22 − 2 = 4194302, answering both of [Zhi-Wei Sun’s LCM questions](https://mathoverflow.net/questions/507228) at this fixed length. The related product question is separate.

## Minimum and first interval

Write F = k!. Every product of k consecutive positive integers is divisible by F by the binomial coefficient identity. For each prime p ≤ k, write Q_p for the full power of p dividing F. Assign each Q_p to one summand divisible by it. The assigned powers are pairwise coprime, so the summand is at least their product. Expanding the product of the factors 1 + (Q_p − 1) shows that it is at least 1 plus the sum of these increments. Thus every sum is at least

    N = k + ∑ (Q_p − 1).

Taking those powers separately and filling the other positions with ones attains N, with LCM equal to F.

Leave the prime powers in place and replace the ones by divisors of F. If the increments so far fill [0,A], use as the next menu the longest initial segment of the sorted divisors, beginning at 1, with each gap at most A+1. If its final member is d, translating [0,A] by each increment in this menu fills [0,A+d−1]. Starting from A = 0, this proves the initial intervals below. The verifier constructs all divisors by multiplying out the prime powers, and logs the final member used at each step.

The full prime powers are [524288, 19683, 625, 343, 121, 13, 17, 19]. Thus N = 545123. The interval computation with the free positions reaches 4295266908463286340721.

## Allowable multipliers

Index positions i from 0 to k−1. Put A_i = i!(k−1−i)!. Fix a start residue R modulo p₀. For every prime p below k, let H_p be the largest power of p at most k. Form d_i as the product of the full p-parts of A_i over the primes for which gcd(p₀,H_p) divides R+i. Use any positive multiplier c_i satisfying

    d_i divides c_i and c_i divides A_i.

For every positive r congruent to R modulo p₀, define x_i = c_i(r+i). First, x_i divides the block product. The i terms to the left of r+i have product divisible by i! and the terms to its right have product divisible by (k−1−i)!.

To prove equality of the LCM, take any prime p and choose i for which r+i has maximal p-adic valuation h. Every difference j−i with j distinct from i has valuation at most h. Otherwise p^(h+1) would be at most |j−i| < k and the block would contain a multiple of p^(h+1), a contradiction. If the difference has valuation less than h, then r+j has that same valuation. If it has valuation h, then r+j has valuation at least h, hence exactly h by maximality. It follows that the product of the other terms has the p-adic valuation of A_i.

For p < k, a multiple of H_p occurs in the block, so the maximizing term r+i is divisible by H_p. Thus gcd(p₀,H_p) divides R+i. Our condition makes the p-part of c_i equal to that of A_i. For p ≥ k both p-parts are 1. In all cases x_i supplies the entire p-part of the block product. This proves the claimed LCM.

Let S = ∑ c_i, called the slope below, and T = ∑ i c_i, the first moment. The sum of the x_i equals Sr + T. For any n ≥ (k−1)S with n ≡ SR + T modulo p₀S, the integer r = (n−T)/S is positive since T < (k−1)S, and it belongs to the required start class.

## Menus shared across start classes

A table row can specify several start residues with a common modulus p₀. The verifier enumerates them and takes, separately at each position, the least common multiple d_i of the required divisors computed above. This only restricts the menu, so a row can be used with any start class it lists. The row may also prescribe stronger requirements at designated positions. At each such position the verifier replaces d_i by an explicitly supplied multiple of d_i that still divides the cap A_i. In particular, choosing the full cap fixes the corresponding coefficient.

## Certifying intervals of moments

Split the positions into low, middle and high groups. Write q and Q for two positive integers with q dividing Q. In these groups use scales 1, q and Q respectively. At each position i with scale b_i, use the baseline m_i = lcm(d_i,b_i) and reject any baseline that does not divide A_i. Consider coefficients c_i = m_i + b_i z_i, taking z_i from the finite list of nonnegative integers for which c_i is a multiple of m_i and divides A_i. These menus ensure all required divisibilities.

Write B = ∑ m_i and W = ∑ i m_i. Require fixed sums t, y and h for the normalized increments z_i in the three groups. The verifier checks

    S = B + t + q y + Q h.

The sums of the multipliers therefore equal S. In each group form the set of moments ∑ i z_i conditional on the prescribed total. Call the resulting three sets U, V and Z. The full moment is W + u + q v + Q z, with independent choices u ∈ U, v ∈ V, z ∈ Z.

For finite sets X, Y of nonnegative integers and a positive integer b define

    C_b(X,Y) = ⋂_{a=0}^{b−1} { (x−a)/b + y   |   x ∈ X, x ≡ a (mod b), y ∈ Y }.

Whenever j ∈ C_b(X,Y), every integer from b j through b j + b−1 belongs to X + b Y. Indeed the corresponding choice for residue a gives b j + a. Apply this first with b = q to U,V. Each index in the result C certifies a full q-block of possible low and middle contributions. Next put D = C_{Q/q}(C,Z). For j ∈ D the indices in C + (Q/q) Z cover every integer in the block starting at (Q/q) j of length Q/q. Replacing each index by its entire q-block shows that every moment from W + Q j through W + Q j + Q−1 occurs.

A row with no middle group uses y = 0 and q = Q. The verifier then takes D = C_Q(U,Z) directly. In all cases consecutive indices give full intervals, and retaining the two longest intervals can only weaken the coverage guarantee.

The function `moments` starts with the pair (sum, moment) = (0, 0) and adds (x, i x) for each allowed increment x at position i. Each state is a bitset of possible moments at a fixed sum. A suffix subset-sum check discards only totals that cannot extend to the requested sum. The function `compress` implements the intersection above by taking bitwise unions of shifted copies of the second set for each residue, then intersecting across all residues.

## From intervals to all residues

The row period p₀ divides P and every slope S divides M. The translated interval of moments therefore certifies a periodic interval of sums modulo p₀S, and this stride divides PM. Reflection gives another valid interval. Reverse the multipliers and use start class −R−(k−1) modulo p₀. The A_i and d_i reverse because divisibility is unchanged by negation. The reflected moment equals (k−1)S−T. This gives the negative sum class modulo p₀S.

For each stride the verifier merges overlapping or consecutive intervals within one period of that stride. It checks a chain of periods, each dividing the next, ending at PM. Initially all residues are untreated. When increasing the period by a factor f, it copies each untreated interval to the f translates in the new period. It then subtracts the periodic intervals from any unused rows whose strides divide the new period. The remaining intervals therefore contain every residue class still needing proof. The last list must be empty. This finite calculation checks PM residue classes while storing only interval endpoints.

The optional C++ helper calculates the same sets of moments as the Python function. It stores a nonnegative integer at each sum. For each allowable increment x at position i, it shifts the corresponding integer left by i x bits and combines alternatives using bitwise OR. The helper only accepts a small menu of increments and returns a bitset. All divisibility checks, construction of menus, certification of complete blocks, and checks of coverage take place in Python.

| Parameter | Value |
|---|---:|
| A = lcm of the A_i | 51090942171709440000 |
| λ = lcm(1,…,k−1) | 232792560 |
| Row periods p₀ | 55440 |
| P = lcm of row periods | 55440 |
| C = M = lcm of slopes | 144850316688000 |
| Largest slope | 144850316688000 |
| Distinct slopes | 179 |
| Certificate rows | 8525 |
| Common period PM | 8030501557182720000 |
| Tail begins | 3041856650448000 |

Here A = (k−1)! because all the A_i divide that factorial and both endpoint caps equal it. Each row period divides λ and the largest slope is below A. The initial interval overlaps the infinite tail, completing the argument at k = 22.

## Prior work and scope

[Zhi-Wei Sun](https://mathoverflow.net/questions/507228) posed the questions. [Yizhi Jiao](https://github.com/lefttosolve2/open-math-agents/pull/130710) established the minimum and progression constructions. [Sunidhi Ashtekar](https://github.com/lefttosolve2/open-math-agents/pull/221809) and [dzako](https://github.com/lefttosolve2/open-math-agents/pull/299883) supplied factorial intervals. The latter also supplied periodic multiplier masks and first-moment computations through length 9. [xup5](https://github.com/lefttosolve2/open-math-agents/pull/230227) developed the maximal-valuation principle. [yxchen-leo](https://github.com/lefttosolve2/open-math-agents/pull/303083) and [para1lel](https://github.com/lefttosolve2/open-math-agents/pull/318012) developed local lifting and finite checks including reflection. [Falcury](https://github.com/lefttosolve2/open-math-agents/pull/300515) reported external cyclic covers through length 10. [moussan](https://github.com/lefttosolve2/open-math-agents/pull/343151) considered mixed strides in a common period. Notes 2736937 and 2736946 by yxchen-leo on the [R1.H1 board](https://lefttosolve.com/api/desk/board?problem=mo-507228.R1.H1) describe an asymptotic argument without an explicit small cutoff.

The computation here uses up to three normalized groups of increments and intersects their attainable moments across all residues of the scaling factor. These checks apply only to the stated length. They are executable integer proofs with a mathematical argument and have not been formalized in Lean.
