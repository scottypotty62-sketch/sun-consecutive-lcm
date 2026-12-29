# Standalone Lean proofs for the LCM question

Use a Mathlib project with Lean 4.33.1, as pinned by the Left to Solve project used for these tests. In a project with built dependencies, run `lake env lean /path/to/SunTen.lean`. The result at the end of the file prints the dependencies for the two theorems. A successful run is captured in SunTen.log. The header cites earlier work on the argument and the original question.

SunTen.exact_ten gives the equivalence for all natural n with threshold 375. SunTen.original_threshold gives Sun’s weaker threshold at ten. The file does not claim the theorem for all lengths.

## A sharp universal divisor

FreeLCM.lean is a separate standalone file using the same Mathlib installation. Run “lake env lean /path/to/FreeLCM.lean”. Its output is in FreeLCM.log.

For each k ≥ 2, assign each prime below k to a site where its valuation is maximal in a given block of k consecutive positive integers. SunFree.Free means that the site can be left unassigned. SunFree.available is the gcd of (k−1)! and the product of all the other entries. SunFree.universal_iff_dvd states that the divisors available at all such sites in all blocks are exactly the divisors of gcd((k−1)!, k! / lcm(1,…,⌊k/2⌋)). SunFree.common_dvd gives the construction's direction directly. The proof uses Kummer’s theorem. Necessity comes from the lower half of a single block.

No claim of formal verification of the complete manuscript is intended.

## Eleven terms

Run `lake env lean -j1 /path/to/SunEleven.lean` with the same Mathlib project. The standalone file reuses some names in SunTen.lean, so check these files in separate Lean runs. The declarations `SunEleven.exact_eleven` and `SunEleven.original_threshold` are the exact half-line with threshold 386 and the weaker original threshold. The build log records the printed axioms. The proof checks 42 compressed words separately as data paired with their proofs of correctness. This keeps memory use down.

The independent arithmetic replay at eleven in the small folder uses slope 32,400 and period 1,944,000. The Lean implementation uses slope 42,000 and period 2,520,000. It certifies the tail starting at 462,000 and joins this to the factorial interval. Its outer positions are 0 through 3 and 7 through 10. For each grid the entries at those positions are multiples of 56 with at most one exception. The exception has a stated residue that is a multiple of 7. The three remaining positions are explicit.

The optional file [length11-centers.tsv](length11-centers.tsv) lists the 1,027 center entries across the grids. The six columns are start class R, exception index i, residue b, c₄, c₅, c₆. Zero b means no exception. The Lean file contains all numerical data it needs and takes no input from this file.

## Correcting two moments

[SunDigits.lean](SunDigits.lean) is a standalone proof of the exact last step in Section 9. Run `lake env lean -j1 SunDigits.lean` from this folder in the same Mathlib environment. [The log](SunDigits.log) shows that the three theorems depend only on propositional extensionality and quotient soundness.

Use a list of pairs (radix, left index) in increasing order of place value, putting the last pair separately. `Ready` imposes the divisor conditions for each place. `Reach` gives a positive divisor of G for each entry and certifies the total change in both the sum and the first moment. `window` proves a full interval of reachable moments with a controlled offset. `interval` removes the offset at a small cost in length. `correction` shows the stopping test suffices with the exact half-period shift in the manuscript.

These results treat the arithmetic of the reserved pairs. Verifying the choice of disjoint positions, analytic estimates, approximation and descent is still required for the complete Lean proof. This supplementary file was checked separately from the submission files.

## Approximating rationals from below by divisors

[DivisorNets.lean](DivisorNets.lean) proves the interval arguments in Section 5b using rational inputs. It uses a numerator and denominator to avoid any dependence on floating point or logarithms. Run `lake env lean -j1 DivisorNets.lean` with the same Mathlib version. [The build log](DivisorNets.log) records the axioms.

- `Cover X V W D` gives a positive divisor d of D with z/(1+1/X) ≤ d ≤ z for every positive rational z between V and W/X.
- `ratio` proves the pair test, doubling and smooth-factor extension. It even reaches the endpoint (1+1/X)D/V with the notation in the manuscript, which covers D/U since V ≤ U.
- `start` and `addPoint` check the wrapped mantissa list one divisor at a time. `cyclic` proves the repeated-doubling and smooth-factor extension for any such starting net of width at least a factor of two.
- `reciprocal` proves the complementary-divisor rule.

The numerical input tables and their divisibility conditions are still separate arithmetic checks. The application in Sections 8–9 uses only rational coordinates. This file does not by itself certify a particular table or prove the real-variable version.

## Rounding a pair and controlling the new residuals

[SunDescent.lean](SunDescent.lean) uses the preceding divisor approximation file. The following commands run both, from the kernel directory under the same Mathlib environment. The second command adds the local directory to the module search path.

~~~sh
lake env lean -j1 -o DivisorNets.olean DivisorNets.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 SunDescent.lean'
~~~

The proof works with exact fractions. [The log](SunDescent.log) shows the axioms. Given the two initial moment inequalities, local divisor covers, and scalar inequalities on the cap, target and shrinkage factor, `SunDescent.step` chooses the actual two positive divisors. It proves the updated mass is integral and within the new cap interval. It also proves the absolute error bound for the new first moment, multiplied through by the new residual mass. The implication does not build the schedule or check the inequalities at each pair.

## Finite and unbounded ratio tests

Build DivisorNets.olean as above, then check `DyadicNets.lean` and `UnboundedNets.lean` in the same way as SunDescent.lean. For example, the three dependent files can be checked together as follows.

~~~sh
lake env sh -ec 'export LEAN_PATH=".:$LEAN_PATH"
  for name in SunDescent DyadicNets UnboundedNets
  do
    lean -j1 "$name.lean"
  done'
~~~

[DyadicNets.lean](DyadicNets.lean) formally verifies the three finite tests starting at 4096, 8192 and 16384. In each, it checks the sequence of ratios, the factor-of-two range, the bounds on both products, and divisibility by the required half-factorial. A decreasing list of positive indices gives an explicit subproduct of that factorial. Data are checked by the Lean kernel. [The printed axioms](DyadicNets.log) are the standard ones. The optional `python3 -B generate_dyadic.py` recreates the source from DyadicBody.src and the previously saved [table](../tail/dyadic.json). Run the generator in a scratch copy.

[UnboundedNets.lean](UnboundedNets.lean) proves the doubling argument with two copies of each ratio for arbitrary ladder length. The hypothesis `Band` means that the excess of u/v above 1 is between 1/(2p) and 1/p. The polynomial identity used to obtain a constant gap for large indices is checked separately. [See the log](UnboundedNets.log). Fitting all of the larger factors into a factorial, giving the parameter estimates and connecting them to the complete schedule are additional tasks.

The new proofs are separate from the upstream batch and have no dependency on the pending reduction.

## Counting primes for all lengths from 4096

[PrimeBound.lean](PrimeBound.lean) proves the numerical bound used at the start of Section 10. Its proof is independent of the Python sieve. Run `lake env lean -j1 PrimeBound.lean` within a Mathlib project. [The log](PrimeBound.log) records the axioms.

For every natural n ≥ 4096, the theorem `SunPrimeBound.main` gives 25π(n) ≤ 4n, with π(n) the number of primes up to and including n. For n through 16384 it deliberately overcounts by taking every positive integer up to 60 and then every integer coprime to 60!, including composites. The Lean kernel checks 64 blocks of 256 integers. The general bound follows by strong induction using the product of primes in the upper half and a single binomial coefficient.

This appendix was finished after the manuscript PDF. The remaining formal tasks include full coverage through length 22, the schedule and slot arguments at 23 and above, the analytic estimates and their combination with these lemmas.

## Completing all steps of a supplied schedule

[SunSchedule.lean](SunSchedule.lean) was completed after the PDF. It connects the rounding and mixed-radix proofs. In a scratch copy, compile the local dependencies in order.

~~~sh
lake env sh -ec 'export LEAN_PATH=".:$LEAN_PATH"
  for name in DivisorNets SunDigits SunDescent
  do
    lean -j1 -o "$name.olean" "$name.lean"
  done
  lean -j1 SunSchedule.lean'
~~~

[The log](SunSchedule.log) records the axioms. A region controls the mass by an integral cap and the moment by a center and radius. The legality tests are stated for the entire region, so their hypotheses do not refer to intermediate choices of divisors. The theorem `SunSchedule.advance` maps each allowed state to the next region using two actual positive divisors. The theorem `SunSchedule.realize` iterates this implication over an arbitrary finite list, proves that the remaining moment is a nonnegative integer, and invokes the exact last correction. The witnesses are the divisors for all the individual sites, with equations for the two running totals.

This result is conditional on explicit data. The manuscript supplies the argument that constructs appropriate lists for lengths at least 50. Lean still needs the construction of the lists, the disjointness and placement of their sites in the block, the verification of the scalar and divisor conditions, and the assembly into a proof of the main conjecture. The intermediate range has its own construction.

## From the schedule to a block in the fourth hypothesis

These three files were also completed after the PDF. They prove one conditional result in stages. Work in a scratch copy with the same project.

~~~sh
lake env sh -ec 'export LEAN_PATH=".:$LEAN_PATH"
  for name in DivisorNets SunDigits SunDescent SunSchedule SunTotals SunLayout
  do
    lean -j1 -o "$name.olean" "$name.lean"
  done
  lean -j1 SunBlock.lean'
~~~

1. [SunTotals.lean](SunTotals.lean) constructs the actual ordered rows of indices and coefficients. It proves the two exact totals, including the half-period shift. If the start is s, the increment in the weighted sum is R times s plus the integer part of T/2 plus B. [Axioms](SunTotals.log)
2. [SunLayout.lean](SunLayout.lean) combines the chosen entries with fixed rows. If the specified indices form a permutation of 0 through k−1, it obtains a coefficient vector on Fin k. It preserves every fixed row, the individual positive-divisor conditions at variable sites and both totals. [Axioms](SunLayout.log)
3. [SunBlock.lean](SunBlock.lean) checks the implication for k ≥ 50 from these data to a valid block of the fourth hypothesis of the proposed reduction. The data must satisfy the schedule inequalities, permutation test, divisibility and prime-owner conditions, total cap and target identity. None of the inputs specifies the final variable coefficients. The theorem SunBlock.same proves by reflexivity that the formulation using Block agrees with a copy of the fourth hypothesis. [Axioms](SunBlock.log)

The large-length formal proof still needs to construct such data for every required k and n. In particular, proving that there are enough suitable disjoint sites and that each selected modulus is available requires arithmetic beyond the permutation test. The case 23 through 49 and the shorter finite covers also need their own arguments. The new files do not depend on the upstream project or appear in the pull request.
