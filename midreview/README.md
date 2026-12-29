# Sun LCM, lengths 23 through 49

This is an independent computational and mathematical audit of Sections 12a–12i of *The exact range of sums in Sun's consecutive-product LCM problem*, dated December 29, 2026. The audit assumes the earlier weighted-block criterion and common-divisor lemma. It covers the construction above the factorial boundary. The original audit leaves the initial interval, other lengths and priority to separate reviews. Additional Lean work in this directory extends the construction down to length 17 and proves interval unions at 14 and 15 conditional on supplied local statements.

See **STATUS.md** for completed runs and remaining checks. No result here establishes the whole conjecture in Lean. The independent programs were designed from the manuscript and the proposed numerical witnesses before inspecting the accompanying verifier implementations. The three data files under `inputs/` are the existing parameter table and two rational schedule tables. Their SHA-256 values are listed in `param.sha256`. All other data used by this audit are recomputed.

The Lean development uses a smaller family of numerical witnesses. See **REDUCTION.md** for the proof changes, and **LEAN.md** for the formal scope and module dependencies. Use `python3 -B audit_routes.py` to check those rows directly against the exhaustive profiles. Run `bash replay_sources.sh` to regenerate the numerical witnesses for the Lean checks and compare the resulting source files byte for byte. For a separate numerical check of the length-17 decision trees, run `python3 -B audit_join17.py PATH`, where PATH is the directory containing the companion Lean sources for both length-17 families.

## Replay

From this directory run `bash replay.sh`. This needs Python 3.10 or later with assertions enabled, GNU C++17 on a 64-bit Linux system and GMP with C++ headers and libraries. The first run used Python 3.12.16, GCC 14.2 and GMP 6.3.0. The script checks the supplied input checksums, works in a temporary directory and removes that directory on exit. For separate steps run the same commands in a scratch copy. Keep Python assertions and C++ assertions enabled.

The full divisor merge dominates the runtime. The denominator tables are regenerated from the moduli, without a dependency on any certificate emitted by the manuscript's verifier. The log files document observed check results. The programs do not parse the log files.

## From primes to the first residual

Write K = k−1, M = K!, Aᵢ = i!(K−i)!, and let π be the number of primes strictly below k. Assign each such prime to one maximizing site for its valuation. The positive coefficient at an assigned site i is the product of the corresponding prime parts of Aᵢ. Each divides Aᵢ. All these coefficients together have product dividing M, since Aᵢ divides M and each prime has only one owner. At each unassigned site the common modulus G divides the available complementary product by Section 5. Consequently lcm(G,Aᵢ) also divides that complementary product. `bounds.py` checks both formulas for G and its support divisibility in every length. These facts justify using positive divisors on all free sites while keeping the owners fixed.

### Lengths 33–49

For w+1 points on the circle of circumference B* given by the multiples 0 through w of n/S*, a coincident pair or a shortest arc gives u in [1,w] with n/(S*/u) within B*/(w+1) of a multiple of B*. Rounding the initial block start adds at most one half. The inequality K/2+t < B* leaves exactly one multiple of B* in the block, in the allowed central zone. It therefore owns 2. Its cost is at most C₂, recomputed by taking the maximum over *all* central positions and comparing it with the endpoint factorial expression. Any other site's cost divides the odd part of M.

There is at most one cost above √M. For the possible exceptional cost take the larger of the separate mass bounds and, independently, the larger of the separate moment bounds. Ordinary ones and the four virtual positions add at most k+2U mass and K/2 times that much centered moment. This gives exactly C and Z* in Section 12a. The initial residual has R ≥ S−C and |B−KR/2| ≤ S/2+Z*. The code recomputes each admissible denominator and the initial λ and Q, checking 0 < S−C, QK > π and S ≤ M. Since n ≥ k!, rounding gives r ≥ 1, also when n = k!.

### Lengths 23–32

The analogous allowance E* excludes one largest assigned cost. The second is at most √M and any third or later cost is at most the cube root of M by the product bound. The power of two in E* upper bounds this cube root. This budget includes all ordinary ones and the virtual sites for the new block, independently of their locations.

For each prime p let H = pᵃ be its highest power at most k. The original nearest block fixes y at a largest assigned site i. A maximizing prime must divide y to exponent at least a. At valuation exactly a, if |2i−K| > H, stepping H toward the center finds a strictly closer multiple, so i cannot own p under the original tie rule. Equality in this test is retained. On failure of the original bound the checked multiplier m divides y by its factorization against the *lower* valuation endpoints. The proposed new start is y/m−j₀. Its error bound is e = (1+|m(2j₀−K)+K−2i|)/(2m) by substituting the original rounding error. The inequality e < K/2 and S=mS* ≤ M force the new start to be positive.

With the shifted interval [l,h] for vₚ(y/m), if l > a or l = a and H exceeds both available side lengths at j₀, p is forced there. This saves at least max(0,f−1) sites when f primes are forced. If h ≤ a and a second H-multiple exists, then j₀ loses any tie. For any other potential owner j, pˡ divides j−j₀, and p^(h+1) cannot divide this difference if h < a. These necessary conditions only enlarge the set of possible owners. Every original and shifted rule was also tested by truncating valuations at a+1 and enumerating residues modulo p^(a+1), including y ≡ 0. This truncation preserves the maximizing set because p^(a+1) > k and thus at most one valuation can exceed a.

`scale.py` checks every original site and valuation-vector combination. It compares the two inequalities of (A) by multiplying out denominators and solving for the largest passing integer z = 2me. In particular, with L = 100λ, Q₂ = 200Q, r₀ = S−c−E*, test 100r₀ ≥ LS and

    100 S z ≤ m ((100−Q₂) K r₀ − 100 (|2j−K| c + K E*)).

It separately enforces z < mK. In a rescaled block every possible largest site j passes, including sites for which the prime mask is empty. The calculation covers all unbounded endpoint intervals. A choice of j₀ nearest to the ideal value or one of its two neighbors suffices. There is no requirement that every such choice succeed.

## Pair availability and affine descent

Replace π below by the certified bound P = π−ν on the number of occupied sites, with ν = 0 in the upper range. At exterior rank j the total skipped occupied sites at both ends is at most P. Once s exterior pairs have been removed, suppose v occupied sites were cut off too. Matching neighbors on the remaining interval leaves at least ⌊(k−2s−v)/2⌋−(P−v) intact adjacent pairs. The script checks this for every v. Reserving the first and last gives start distance at least 2(⌊k/2⌋−s−P−1). There are at least k−P−2s−4 free sites left. Taking the J outermost at each end and pairing from inside out gives successive widths at least g+2l by counting the unused middle sites. Any unused free sites keep coefficient one.

The schedule validator reconstructs each successive cap and shape from scratch. It uses all exterior endpoint pairs consistent with the total deficit, and all interior sites for the nested steps. The first share bound is checked directly over a superset of legal exterior pairs, including the asymmetric cases. For later exterior steps the next center stays between the sites. For nested steps the factor (K−2s)/(g+2l) bounds a possible adverse displacement. The lower bounds keep both increments nonnegative, so their sum R−ρ puts each below A. If the last step has no successor, ρ=0, and any center in [0,K] can be used.

For a proposed successor [L,U] and targets zₚ,zq, set tᵢ=azᵢ+b. The endpoint distance bound and tₚ+tq ≤ E give F_L+F_U ≤ ρ(U−L). Therefore f(c)=ρ(c−L)−F_L(c) satisfies f(L) ≤ 0 ≤ f(U). This is an affine function over the rationals. If f(L)=0 choose L. Otherwise choose

    c = (L f(U) − U f(L))/(f(U) − f(L)).

This gives the required zero by substitution, even if f(U)=0. Only the affine allowances enter this choice. The rounded divisors need no continuity. Substituting the nonnegative individual errors into the two moment inequalities gives L R' ≤ B' ≤ U R'. The actual new R' is integral since it is R+2 minus two integer divisors. This justifies the floor in A' and the weak lower bound λ'A' ≤ ρ. When δ > 0 the next mass is positive. At the last step R'=0 is allowed and forces B'=0. The script checks exact stopping, including equality at k=26, m=77 and k=31, m=6.

## Divisor profiles

`profile.cpp` enumerates every positive divisor of each of 148 distinct moduli by splitting its prime powers into disjoint sets. Sorting one list and merging its positive multiples by the other list gives every divisor once. The checks enforce strict order, correct product counts, endpoints 1 and F, and no gap larger than its lower endpoint. Arbitrary precision integers are used for products and comparisons. The sole gap quotient converted to an unsigned long is first proved below 2^50 by the branch that computes it.

For consecutive u < v, the integer floor(u/(v−u)), capped at 2^50, is charged to both endpoint bins. Every dyadic bin touched by the gap is covered because v ≤ 2u. If X denotes a resulting bin minimum, rounding z in this gap to u incurs an error at most z(v−u)/v ≤ z/(X+1). At an exact divisor the error is zero. `bounds.py` checks the endpoint y of each relevant subinterval by requiring X ≥ ceil(y/(a y+b)−1), with positive denominator. This is sufficient since z/(a z+b) is nondecreasing for positive z and a,b ≥ 0.

The computation uses the full set of divisors. It bypasses the original program's binary mantissa lists, removed power of three and rescaling logic. A successful check proves the sufficient approximation for the stated schedules independently. Conformance of a particular constructor's search heuristics is a separate question.

## Exact terminal correction

The two real reference totals in Section 12e are affine in (R,B) on the triangle with corners (0,0), (N,0), (N,KN). Checking them at those corners for every legal pair of starts proves the claimed bounds everywhere. Rounding the chosen b changes it by at most 1/2, and the two half-integer floors together cost at most 1/(2D). This is strictly less than one in total since D ≥ 2. The integer h left over satisfies |h| ≤ ⌊D/2⌋, including the half-way tie. The virtual moment is nonnegative and at most K times the virtual mass since q+1 ≤ K.

`quad_by_sum.py` computes the four-site test in a different order from either supplied C++ program. Given S = a+b and t = h+jD, split ⌊S/2⌋+t into positive divisors x+y and the complementary total into positive divisors u+v. A bit set at A in the sumset of the two first-coordinate lists means A=x+u exactly. Thus a=A−j is feasible, by a right shift for j positive and a left shift for j negative. The use of at most U+J for every positive divisor is lossless for the proposed range of j since its own pair sums to at most U+J. Integer bitsets use unbounded precision. Each S checks every feasible a, every h and all D ≥ max(2,2|h|). The script compares its test count to the closed-form size of the domain.

The resulting coefficients in order are u,x,v,y. They sum to T and contribute moment pT + D(b−j) + x+y = pT + Db + ⌊T/2⌋ + h. Substitution gives exactly the virtual moment plus B. Likewise T is the virtual mass plus R. No rational targets remain at the end.

| Supporting G | (a,b,h,D) cases | Misses at j=0, counted as triples | Cases left one move short | Maximum needed | 
|---|---:|---:|---:|---:|
| G(23) | 1,125,692,631 | 4,738,218 | 6 | 5 |
| G(32) | 6,640,570,350 | 477,540 | 166 | 2 |

The quoted maximum moves are sharp for the stated rectangular domains. For G(23), (1048,1658,10,20) requires |j|=5, with (768,275,675,988) working at j=−5. For G(32), (2119,2643,0,42) requires |j|=2, with (2108,9,357,2288) at j=−2. These examples concern the enlarged test domains. They need not occur for actual blocks. In fact the virtual formulas give the useful restriction T ≤ L₀+U+1 by summing both strict ceiling upper bounds and using KN/D ≤ U−L₀−2.

## Implementation comparison and limits

The supplied gap code normalizes odd divisors with a checked bit limit. The wrap comparison doubles the next mantissa and still fits the unsigned 128-bit type. For a removed factor with b binary digits, z divided by that factor can only land in bin j−b or j−b+1. The shorter slice at the upper boundary is valid because z does not exceed the full modulus. The supplied alternate four-site search permits more moves than the headline values. The independent calculation above enforces exactly the stated limits. The supplied Python wrappers check the explicit success marker of the terminal verifier.

No counterexample or mathematical gap was identified in the derivations reviewed here. This is a private AI-assisted audit. Repeated numerical verification still depends on the code, inputs and runtime. Formal conclusions and open obligations are distinguished in the status file.
