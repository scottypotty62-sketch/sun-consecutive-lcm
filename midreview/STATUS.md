# Intermediate review status

Private checkpoint, December 29, 2026. The original review covers the weighted-block construction at lengths 23 through 49. Subsequent checks include shorter lengths as recorded below. The audit began at 12:52 UTC.

| Check | Outcome |
|---|---|
| Four-site split check using transposed bitsets | Passed 7,766,262,981 quadruples in 34.3 seconds |
| Direct and shifted valuation masks | Passed 1,268,318 residue cases |
| Scale choice and inequalities (A) | Passed all 479,160 rows, with 81,652 rescalings. The mask and scale checks took 54.5 seconds |
| Site counts, geometry and successive rational parameters | Passed all 231 plans and 2,046 steps |
| Dyadic requirements, including all sites at nested steps | All 84,912 interval checks and 11,662 distinct modulus-bin requirements passed. The final schedule validation took 8.3 seconds |
| Independent exhaustive divisor merge | Passed all 1,536,365,848 divisors counted over 148 distinct moduli in 46 minutes 23 seconds |
| Lean | The four-site endgame is proved under the explicit spacing hypotheses by SunTerminal.finish. All 83 batches and both masks are checked in the kernel. SunMiddle.applySchedule discharges the terminal and support conditions in the conditional weighted-block theorem. Lengths 33–49 are reduced to local ordinary-step and divisor certificates by SunRouting.upperFromLocal. SunProfile.net35 checks the requested common divisor profile for length 35. SunProfile.rebase and SunProfile.shared permit reuse at larger moduli and across different positions. See LEAN.md |

The reduced routes are also checked separately, with 197 plans, 1,950 ordinary rows and 12,686 interval checks against the independently computed profiles. See `REDUCTION.md`.

The kernel has verified the shared profiles at lengths 23–49. The explicit route checks establish `SunCriterion.Local` for the selected scales at lengths 23–32. They also establish `SunExact.BlockAt k` for lengths 33–49. The theorem `SunCases.upper` in `SunRangeUpper` combines the whole range 33–49. All 29 candidate local routes for length 21 and all 27 for length 22 have also been verified. The interval unions at lengths 14 and 15 are proved conditional on the 129 and 502 selected local statements, respectively. At length 20 all 98 terminal partitions and 16 local schedules are complete. At length 19 all 89 terminal partitions and 23 local schedules are complete. At length 18 all 32 terminal partitions and 20 local schedules are complete. At length 17 all 41 terminal partitions and 30 schedules are complete.

At lengths 17 through 22 an additional 243 route variants, 1,072 steps and 9,182 interval checks passed independently using `extras.out`. The additional global intervals are covered by a separate proof conditional on local feasibility.

Independent traversals of the companion decision trees checked all 50,986 leaves, including 17,219 for length 17 and 33,767 at lengths 18 through 32. These checks validate numerical obligations on the selected schedules. The proof of their implications for actual sums uses the companion Lean modules. A separate replay regenerated all 501 generated Lean sources and matched the development copies byte for byte.

The independent mathematical and computational audit of Sections 12a–12i is complete. No gap was identified. The Lean work in this directory covers the indicated local and interval results. For the scope of the assembled formal proof see the root tracker.
