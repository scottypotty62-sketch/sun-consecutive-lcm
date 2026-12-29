# Thirteen interval certificates for lengths 301 to 4095

Prepared 29 December 2026 for Scott Patterson with OpenAI Codex.

The theorem **SunMid.exact_mid** in SunMid.lean establishes the exact sum criterion for every length from 301 to 4095, including all targets below and above the factorial. The companion modules of the central Lean project supply the reduction to the block construction and the common modulus. This proof uses the two-region bridge SunTail.finish, whose hypotheses appear in TailStatement.lean. The bridge includes the two-region choices of sites. No numerical witness depends on the choice of target, block, or prime owners.

## The interval tests

For one interval [a,c], let k be any integer in the interval. Write M = (k−1)!, let ℓ be the base-two exponent with 2^ℓ ≤ k < 2^(ℓ+1), and let π count the primes strictly below k. The interval stays within one exponent. The certificate supplies a common bound P ≥ π. The first count is obtained by a gcd test. Each subsequent bound extends the preceding count, using the same test. The kernel checks these small counts and all endpoint inequalities.

Every row of MidRows.lean has a lower and upper endpoint, ℓ, P and a tuple (L,g,s,R,N,e,w,h,u). Here L is the size of either end, g the minimum inner width, s the number of exterior steps, R the initial saving in bits, and N an upper exponent with M < 2^N. The high precision is 2^e and its net parameters are at most 2^w. The reserve for nested steps is J = h+u, allowing at most h high-precision steps and u low-precision ones. Put B = R+13s−7. The checker verifies

* 100L ≤ 39a, s,g,J positive, 4c ≤ 2048g.
* 13+P+2s ≤ a/2, and 2J+g−1+P+2s+26 ≤ a.
* 18 ≤ e ≤ w, 78 ≤ min(R,w), c−1+w ≤ B.
* N ≤ B+w+4+(e−1)h, and w+4 ≤ 65+16u.
* P+s ≤ L, and N ≤ (R−78)(L−P−s+1).

The first two tests allow the bridge to reserve exterior sites, choose free digit sites including consecutive pairs where needed, and obtain the remaining nested pairs with increasing width. The next tests ensure there is sufficient space and precision for the scalar reduction. The last line supplies the exterior rank bound.

## Slope and capacities

Use thirteen radices 64 with total T = 2^78. The kernel checks that each a′·64^12 for 1 ≤ a′ < 128 divides 150!, hence every digit at every position divides the common modulus. This works because 150! divides floor((k−1)/2)!, which divides the common modulus.

For j = floor(k/2)−1−2^(ℓ+1)/32 the exceptional owner has charge at most the maximum of j!·(k−1−j)! and the odd part of M. At the lower endpoint the kernel checks that the corresponding binomial coefficient is at least 2^(R+12), and that 2^(R+12) divides (a−1)!. Both facts persist. The binomial index increases towards the middle while the top entry increases, and the factorial remains divisible. So the owner charge multiplied by 2^(R+12) is at most M.

The further test 2^(2(R+25)) ≤ (a−1)! implies Z = floor(√M) ≥ 2^(R+25). Since k+4 ≤ 2^13, we have (k+4)2^(R+12) ≤ Z. Also k+3T+πZ ≤ (k+4)Z, hence the latter residual charge multiplied by 2^(R+12) is at most M.

Choose S = 31! floor(M/(31!·2^R)). This is positive because 31! ≤ 2^113 and R ≥ 78. Thus S·2^R ≤ M < S·2^(R+1). Each required denominator divides S. Combining the two charges gives the bridge's factor 992 since 4·992 ≤ 4096.

At every exterior rank take D = floor(M/2^(R−78)). The product of all losses M/available(i) divides M. Therefore at most L−P−s sites can have loss strictly greater than 2^(R−78), by the last interval tests and M < 2^N. Removing these and at most P occupied sites leaves at least s sites of capacity D in each end, even if all removed sites lie in one end. For nested ranks choose D = floor(M/2^(k−1)). The central binomial coefficient is at most 2^(k−1), so this capacity is valid at every site.

## The two nets

The lower precision is X = 212497. The companion module SunCycle025 certifies its cyclic net. The extension by twelve factors of two divides 150! and gives U = 202717054428064000855051 ≤ 2^78 and V = 2^59. For higher precision each of the six short lists in MidLadders.lean starts with U = V = 1 and uses X = 2^e. Process the list from the right. For each x require

    x ≥ 2,   XVx² ≤ (X+1)U(x²−1),

then replace (U,V) by (Ux²,V(x²−1)). The checker verifies 0 < V ≤ U ≤ 2^w and 2XV ≤ (X+1)U. It checks U·V·2^12 divides an appropriate factorial no larger than floor((k−1)/2)!. Because any prime factor of the remaining multiplier divides M, it is below 4096. SunNets.ratio therefore extends each chain to all required moduli. These exact comparisons matter even at the last few small x. An exploratory square-root heuristic produced overly optimistic terminal choices. The kernel rejected those preliminary candidates. All stored witnesses now pass the direct comparison.

## Cap reductions

At any stage stop if the cap A is less than 2^65. Then 2kA+2 ≤ T. Otherwise one low-precision step is always large enough to meet its lower-size requirements. For each d in {1,2,4,8,16}, start with A = floor(S/d), so A·2^R ≤ M.

At exterior index i keep A·2^(R+13i) ≤ M. This pays U against the exterior capacity. In the first s−1 steps use multiplier 16. The new cap floor(16A/X) is at most A/2^13. At the transition use 2048 so the new cap is at most A/2^6 and 4k ≤ 2048g. The result satisfies A·2^B ≤ M.

At nested indices the budget A·2^(k−1+w) ≤ M now holds, paying either U against the nested capacity. While A ≥ 2^(w+4), take multiplier 2 with X = 2^e. The inequalities 16V ≤ A, 2X ≤ A, and 16k ≤ X·width follow. This step reduces the cap by at least e−1 bits. From M < 2^N and the test on N, at most h such reductions suffice. The remaining cap is less than 2^(w+4), which is at most 2^(65+16u). Each low-precision step with multiplier 2 now reduces the cap by at least 16 bits, so u steps suffice. The construction permits stopping early at any stage.

MidPath.lean proves all these claims inductively for every cap meeting the stated bounds. There is no enumeration of caps. The proof applies independently to all five scales.

## Independent arithmetic replay

Run `python3 -Bu middle.py` from this directory. The program reads the checked Lean lists and numerical rows, verifies the ratio chains and interval budgets, checks each of the 3,795 lengths separately and simulates all five paths at each of the 26 endpoints. This gives 130 concrete paths and 42,239 steps. The script relies on the cyclic result for row 25 and checks its extension parameters. The separate comparison in cross.py also covers the original cyclic-net arithmetic. The Lean proofs use no Python result.
