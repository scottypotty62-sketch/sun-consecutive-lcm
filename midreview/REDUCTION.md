# A shorter numerical certificate for the same construction

The original arithmetic audit uses all 231 proposed plans and verifies the stated bounds as written. The formal proof uses a second family of witnesses. The adaptive decision trees request 69 lower-range scale choices, and lengths 33–49 have 128 ordinary denominator choices. Together these give 197 routes with 1,950 steps in `routes.json`. None of the choices depends on the unbounded integer to be represented.

## Eliminate the occupied sites from the numerical test

Write K = k−1 and let P bound the number of already occupied sites. Use s exterior pairs, followed by nested pairs, and reserve two adjacent pairs for the endgame. For the free set A in the inner strip, the number of available adjacent starts is the size of A ∩ (A+1). The union fits in an interval of size k−2s+1. This yields two starts separated by at least k−2s−2P−2 whenever the latter is at least two. We cap the claimed separation D₀ at 10 because the terminal proof uses this numerical upper bound on D₀.

After reserving four sites, J nested pairs with initial gap g are guaranteed if 2s+P+4+2J+g ≤ k+1. Reading the exterior pairs from outside in and the nested pairs from inside out gives the following uniform widths at rank j, starting from zero.

| Current rank | Lower bound on the width |
|---|---|
| j < s | K−2j−P |
| j ≥ s | g+2(j−s) |

These inequalities hold for every admissible occupied set. The proof uses only the relative containment of successive pairs and the indicated widths and strip boundaries.

## One interval works at both sites

Write V and A for the minimum and maximum incoming residual mass, Q for the incoming fractional trim and ρ = δE for the withheld mass. For the first pair use the fractional share t = (QK−P)/(K−P). For all subsequent pairs use t = Q. Since at most P positions separate the first pair from the two ends in total, both ideal unit shares before withholding are at least t. The transition to either endpoint of the destination interval can remove at most cρ at one site.

| Rank | c | Common lower target | Common upper target |
|---|---:|---:|---:|
| Exterior | 1 | 1+tV−ρ | 1+(1−t)A |
| Nested | (K−2s)/(g+2(j−s)) | 1+tV−cρ | 1+A |

The exterior bound follows because the next interval stays inside the current pair. For nested pairs the entire destination is in the inner strip, so the width ratio gives the stated factor. Each lower target is at least one. For a nested pair this also bounds the other target above by 1+A, by the mass identity. The last step uses its own pair as the destination reference with zero trim and no additional coefficients.

Let Q′ be the next trim. If the next pair has width W, the permissible outward displacement of an endpoint is [δ(1−2Q′)−Q′]W. The bracket is nonnegative. Exterior-to-exterior steps need at most P+1, using W ≥ K−2(j+1)−P. The transition to nested steps needs at most K−2j−g, using W ≥ g. Nested steps only expand the pair. This controls the sum of the left and right error weights at each site, as the distance to the destination interval. The row tests then check a(A+2−ρ)+2b ≤ E, V′ ≤ ρ, and ρ+E < A′+1. The final A′ is the terminal capacity.

## How the shorter schedules were found

At a binary scale with denominator X the downward divisor must retain at least X/(X+1) of the target. Let v be the smaller of the upper target and the right endpoint of the binary interval. The affine requirement for the entire interval follows from b ≥ 0 and v ≤ (X+1)(av+b). Thus for a fixed tentative set of binary scales the minimum b at a given a is the upper envelope of zero and the lines v/(X+1)−av.

For each pair geometry, the search considered intersections of these lines and evaluated the resulting threshold E = [a(A+2)+2b]/(1+δa). Search choices could use floating point. Each selected witness was reconstructed as exact rational numbers and checked again, including that the lower target covers the chosen first binary interval. The outcome needs no optimality claim.

## Reuse a profile across lengths

For a modulus G, normalize a target z in [2^j,2^(j+1)] to the angular coordinate 2^(H−j)z. A point at angle 2^(H−a)d certifies all levels j from a through b if 2^(b−a)d divides G. The actual divisor is 2^(j−a)d. The finite tree either inserts such a point, splits the exponent range, or checks that a gap is already covered at its strongest requested ratio. This permits many levels to use the same point.

If tG divides F, first divide the target by t and use a certificate for G. Multiplying the resulting divisor by t preserves its relative guarantee and gives a divisor of F. A single binary interval in F lands in at most two consecutive intervals in G. Lengths 35–49 reuse the length 35 profile this way. The additional high levels needed for lengths 37, 38, 39, 40, 41, 43 and 47 are small enough for separate sector certificates. At length 37 the additional moduli depend on the available factorial cap, while the requested error guarantee is common to every site.

## Verification

`audit_routes.py` checks every numerical row against `profile.out`, using all relevant site moduli from the original independent exhaustive calculation. This is a separate check from the Lean proof, where the compressed certificates provide the divisor bounds. The Python program uses exact integer and rational arithmetic. It makes 12,686 interval checks.

In `routes.json`, each shape records k, P, s, g, J and D₀. Each row records A, V, Q, δ, E, a, b, t, c, lower target, upper target, first binary exponent and last binary exponent, in that order. The generators read these numbers as untrusted input. The finite Lean checks use kernel reduction throughout.

## Extensions to lengths 21 and 22

The 197 routes above cover lengths 23–49. At the shorter lengths the same numerical row test applies with the revised initial constants in `Sun21Criterion` and `Sun22Criterion`. The files `params21.json` and `params22.json` give P, 100 times the minimum mass fraction, 200 times the initial trim, and five search parameters for each scale. The scalar bases are 2^35 and 2^38 respectively. Each starting mass is the product of its scalar base and its chosen scale.

At length 21 with P=8 the exterior pair may need to be selected after reserving the two terminal pairs. The companion proof first checks whether removing the two extreme free positions still leaves two starts separated by at least two. Otherwise both end pairs are available and can be reserved. The remaining free sites still span enough distance for the first ordinary pair.

The original terminal support also works at length 21 because every selected divisor is at most the maximum total, 1,789. Removing a factor of two from G(23) loses no divisors in this range. The kernel verifies that implication directly. At length 22 the common modulus is exactly G(23).

The raw profiles for these two lengths can be regenerated with the same C++ program as the original audit, using `./profile < extras.in > extras.out`. The shorter-length schedules add 289 ordinary rows and 2,487 exact interval tests to `audit_routes.py`.

## Extension to length 20

The scale base is 37·2^28. The 16 candidate plans use P from five to eight, four-site capacity ⌊3,878D₀/19⌋ and a maximum actual separation of 18. The profile calculation here includes every original site modulus. It adds 69 ordinary rows and 660 exact interval checks to the audit. The exceptional spacing argument allows reserving the two terminal pairs before the first two exterior choices when the usual counting argument would be insufficient. See the companion placement proof. The individual scales and first-step parameters are in `params20.json` with the same field conventions as lengths 21 and 22.

## Extensions to lengths 18 and 19

In `plan19.json`, every job gives its identifier, slope T, approximation denominator W, count P, minimum mass percentage and twice the initial trim percentage. `plan18.json` adds a lower bound D on the fixed mass. The rational schedule for that job starts with cap T−D. The owner inequality involving the approximation error still uses the original T. For both lengths the starting mass is bounded below by the minimum mass percentage times that cap.

At length 19 the additional 23 jobs contribute 108 rows and 1,086 dyadic interval tests. At length 18 a start avoids three residue classes. To account for the multiple of 17, the first variant in each job uses the weaker terminal profile. Each subsequent variant weakens exactly one ordinary rank, starting with the first, and uses the stronger terminal profile. The audit checks all 102 variants, 420 rows and 3,186 interval tests against the independently computed eligible site moduli. These numerical tests neither establish the owner rules nor certify that sites satisfying the prescribed geometry always exist. Those statements need separate proofs.

## Extension to length 17

The length-17 construction starts at one of two slopes, 360·2^17 and 180·2^17. With y nearest to n divided by the larger slope, put r=y−8. A safe r satisfies 1 ≤ r mod 13 ≤ 9, so precisely one site i, with 4 ≤ i ≤ 12, has 13 dividing r+i. If r is unsafe, y mod 13 is in {5,6,7,8}. The nearest integer for the smaller slope differs from 2y by at most one, so its residue lies outside that set. This is the reason for the two slopes. The separate owner argument handles positive starts and any subsequent rescaling.

Each row of `plan17.json` has the same fields as at length 18, followed by a bit. A value of one marks a safe start using the reduced modulus at one site. The four corresponding jobs have five variants each, covering each of four ordinary pairs and the possibility that the final four sites include the multiple of 13. The terminal capacity is ⌊615D₀/16⌋ if the multiple could be in the terminal pairs and ⌊1320D₀/16⌋ otherwise. The remaining 26 jobs use the usual fixed assignments for all primes. All 46 variants pass the independent tests on 186 rows and 1,763 dyadic intervals in `audit_routes.py`.

The initial two pairs need a sharper displacement estimate only when one of their endpoints is the site divisible by 13. If that site is in the first pair, its width is at most 12. The second pair is strictly inside and its width is at least 14−P. Hence neither endpoint can move by more than 12−1−(14−P)=P−3. If the second pair contains the restricted site, its width is at most 11 because both endpoints lie between positions 1 and 15. The next pair lies inside and has width at least g. The displacement bound 11−g suffices. These stricter estimates depend on the actual location of the restricted site. Thus the rank marker must be an equivalence, and cannot merely promise that an encounter implies a marked rank.

The optional script `audit_join17.py` checks these job numbers against the actual companion Lean trees. Run it with the directory containing `SunCase17AP00.lean` and the 33 related files as its only argument. It parses the branch choices, traverses both children of every test, and checks the budgets at every possible resulting owner site. It also checks the selected occupancy and credit bounds, all prime-power lower constraints, allowed slopes and initial denominators. It does not run the original generator. The recorded pass covers all 17,219 leaves. See `join17.log`. This check tests the numerical data, and is separate from the Lean proof that these data suffice for the integer problem.


## Independent cross-check of the adaptive choices at lengths 18 through 32

Run `python3 -B audit_joins.py PATH` with PATH equal to the directory containing the companion `SunFamily18.lean` and subsequent family files. The script reads the actual trees in the `SunCase` and `SunBranch` files. It visits 375 initial site choices and checks 33,767 leaves, matching all 179 selected local schedules. At length 22 the development has five additional local schedules which the final trees do not require.

Each test specifies a prime-power divisibility condition. At a leaf the script checks the slope and occupancy against the profile selected for the current valuation bounds. A move uses the largest assigned cost over a new block. The script tests every candidate for the site giving that cost, and checks the lower bound on previously committed mass when used. At length 18 it checks both adjacent placements because one of them is guaranteed to permit the single reduced modulus. At the other lengths it tests the selected placement. See `joins.log`.

Across both tree checks, 12,810 leaves keep the original assignment and 38,176 try a new anchor. Of the latter, 2,103 preserve the slope. Even a move with the same slope may change the start or the tie rule. Counts refer to leaves of these particular witness trees. They are distinct from the counts of valuation cells in the original arithmetic replay.
