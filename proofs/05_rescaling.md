# How rescaling changes the short-length proof

The progression method in the manuscript is one sufficient condition for the result. The proof modules in this folder's companion lean/ directory also use a direct construction. They do not turn a direct construction into a proof of the original progression condition.

## When a multiplier is too costly

Suppose the intended slope is S, the block starts at r, and a site i with a large required coefficient lies above y = r+i. If m divides y, set the new entry to y′ = d(y/m), and use slope S′ = m(S/d), with d dividing S. The effect on the contribution of that entry has an exact cancellation, S′y′ = Sy. The new start is y′−j. The displacement of j from the scaled old anchor controls the error at the midpoint. There are explicit tests ensuring positivity and that the slope is small enough for the target to be reached. None of the other sites are presumed to keep their old primes. The new owner bounds have to hold at every possible site.

The benefit of d is that a useful larger slope need not be an integer multiple of the old one. The cost is that d may introduce new divisibility at the very site that used to dominate. The test transports prime information through both parts of the ratio. In the Lean development, SunRational supplies the rescaling argument. SunPolicy19 and SunJump19 specify and apply the tests. At length 19 there are 23 schedule entries. newcert/nineteen.py generates a finite tree of possible divisibility states.

## Why length 18 needs two nearby choices

A block of 18 consecutive numbers contains one or two multiples of 17. With only one, the entire 17-part of the product is already present at that entry. There is no need to increase its multiplier for this prime. At the other sites a multiple of 17 in the complement supplies the required factor. At the unique multiple itself a free multiplier needs a more restrictive divisor bound. The relaxed proof removes the factor 17 from the common free allowance, ensuring that use of this site cannot create a spurious extra power of 17.

The choice of an interior location matters. A unique multiple can also fall at a position needed for a correction. The proof excludes starts in the three residue classes 0, 4 and 13 modulo 17. None are adjacent, even cyclically, so among two consecutive possible starts at least one is safe. SunDouble18 checks the errors for both choices, including the relaxed initial error. The final implication is SunRelax.exact18 in SunFree18. This step does not assert the stronger block condition used at 19 and above.

In three of the twenty schedule entries the upper limit on the mass left to distribute uses a positive lower bound for the mass already spent. This credit is justified by forced factors, separately from the upper cost estimates. The search records which factors remain locked. Treating that lower bound as a discount on the maximum cost of an arbitrary site would be invalid.

## Audit order

Read the coverage test for the tree, the schedule checks for its leaves and the final theorem joining those two inputs. A successful enumeration establishes only the first computational test. Accepted intermediate implications may still have undischarged parameters. The tracker records which complete conclusions have passed. Do not infer completion from the presence of a generator.
