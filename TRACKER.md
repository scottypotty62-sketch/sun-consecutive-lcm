# Sun research tracker

**Verification record · 29 December 2026**

## Main result

**Lean accepted the exact threshold theorem for every length k ≥ 3 and both corrected LCM questions.** There are no remaining lengths. This is a local formal proof, pending an external rebuild and review.

The combined proof is lean/SunResolution.lean. The separate SunTargetCheck reuses the upstream predicate and theorem in a fresh namespace. The theorem passes by direct application of SunResolution.original. Read SunResolution.formula for the explicit statement. SunResolution.original gives the original pair of questions. The proof does not assume H3. The product of the summands is a separate question. No new submission, external message or publication was made during this review.


## Reproduction status

The complete local proof passed at 17:23 UTC. The combined theorem uses 1,743 project modules. SunTargetCheck adds the 1,744th. The CP10 archive was re-extracted, all 5,618 manifest entries passed and the final module was rebuilt and replayed using the identified compiled imports. Both generated source sets agree with an independent uncached reconstruction. See track/isolated, track/regen07 and track/screen.md.

A second kernel check of individual modules has passed for 371 of 1,743 at this snapshot. This is an additional audit on top of the successful local compilation. The count measures the second pass only. The record is in track/kernelcp10. A complete fresh build by an outside reviewer is still outstanding.


## Verification map

| Lengths | Present evidence | Remaining work |
|---|---|---|
| All k ≥ 3 | The minimum and initial factorial interval are unconditional. A separate diagnostic tested 16,844 digit tuples, 17,340 blocks, 391,883 free sites and 79,800 shifted pairs. | The endpoint is inclusive. |
| 3–11 | H1 and H2 rebuilt and joined under strict settings. SunExact.short is unconditional. | Preserve the submitted copies and the record of the local changes. |
| 12 | **Complete.** All 236 oriented grids, all 18 channels and the final progression argument passed in Lean. Period 19,800,000. SunTwelve.cover and SunDozen.short. | Recheck in a clean integrated build. |
| 13 | **Complete.** Two arithmetic implementations agree on the new period of 81,259,200. The reduced certificate uses 814 grids, 3,304 slices and 22,102 tuples. All 1,555,200,000 residues also passed in the original replay. | The 98 earlier length-13 modules passed. Two additional modules prove that the least period under these certificate rules lies between 75,473,760 and 81,259,200. The final exact statement compiled with the long-range theorem. |
| 14 | **Complete.** The global coverage proof uses 1,062 steps and needs 159 intervals in 129 rows. All 129 local rows and 147 support modules passed. | The interrupted module passed on retry. SunCheck14.cover has passed. |
| 15 | The separate carry-plane implementation checked all 502 rows, 6,434,355 selected moments, 650 intervals and the full period of 25,401,600,000. | **Complete.** SunFifteen.cover passed with all 502 local rows. All 126 independently regenerated hashes match the proof sources. |
| 16 | A separate carry-plane replay checked 17,762,342 positive group moments across 1,220 rows, 2,040 intervals and a period of 522,547,200,000. | 1220 of 1,220 local rows are registered. The 85,348-step walk passed in SunCover16. **Complete.** SunBands.complete16 supplies all local witnesses. |
| 17 | Two starting slopes, 17,219 leaves, 30 jobs and 46 layout variants passed separate numerical review. SunChoose17 proves the choice of safe start and both end implications. SunActive17 and SunMass17 prove the cost estimates. SunPolicy17 links these estimates to the two types of schedule. | All 30 schedules passed. 34 of 34 branch modules compiled. **Complete.** SunAdjust17.at17 proves the exact answer. |
| 18 | The new argument omits 17 from the prime assignments under an explicit condition and uses pairs of adjacent positions. SunRelax.exact18, SunAdjust18.adjusted and the family check passed. The tree has 4,836 leaves and 20 schedule entries. | **Complete.** SunJoin18 connects the tree and all schedules. SunAdjust18.at18 proves the exact answer. |
| 19 | The new rational change of slope is proved in SunRational. SunAdjust19.adjusted is the general implication. A search uses 23 slope and occupancy choices and 6,859 leaves. | **Complete.** SunJoin19 connects all 19 branches to their schedules. SunAdjust19.at19 supplies the block. |
| 20 | **Complete.** All 7,710 leaves, 16 scales, schedule checks and SunAdjust20.at20 passed. SunAfter20.formula integrates this with all settled lengths. | Keep the axiom reports with the sources. |
| 21 | Verified all 60,526 rows and the complete period independently. A new route uses a restriction on the owner of 3 proved in SunAnchor. **Complete.** Lean accepted all 6,311 leaves, their combination and the 29 schedule entries in SunJoin21. | This proves the block result directly, separately from H3 by the original table. |
| 22 | **Complete.** SunAdjust22.at22 supplies the block via 1,982 checked leaves and 22 allowed scales. SunTwentyTwo.formula joins the ranges. | Recheck in the integrated build. |
| 23–32 | **Complete.** 6,069 leaves and 69 scale-specific local proof obligations. See SunJoin23 through SunJoin32 and proofs/04_owners.md. | Preserve the separation between the new certificates and the original exhaustive replay. |
| 33–49 | **Complete.** SunCases.upper combines every individual block proof. SunFourth.blocks joins this with 23–32 and the range from 50 onward. | Include in clean replay. |
| 50–300 | **Complete.** All 251 lengths, 1,255 paths and 79,000 steps. Seven cyclic rows with 272,626 checked divisors. Reran the 13 batches to expose the stronger block witnesses. | A second isolated build of the earlier version of SunFinite succeeded. Separate declaration replay is in progress. |
| 301–4,095 | **Complete.** Thirteen bands. Separate Python check of 3,795 budgets and 42,239 steps on 130 endpoint paths. | Include in clean integrated replay. |
| 4,096 onward | **Complete.** All 40 modules in the earlier large-range build passed a clean build, plus a separate replay from an empty kernel environment. | Preserve the axiom and source records. |

## How to interpret the result

Read lean/SunResolution.lean, especially formula. Its conclusion displays the positive summands, starting point, sum, LCM, consecutive product and inclusive threshold. The only axioms reported are propext, Classical.choice and Quot.sound. The earlier SunLocks.except_two no longer needs to stand as a conditional result. SunFourth.verified supplies H4 unconditionally. The new length-22 argument proves the required result directly without establishing the particular progression cover in H3. SunExact.from_blocks allows the same approach at other short lengths.

## Cross-checks on the new proofs

The intermediate review reproduced all 501 generated sources and tested 50,986 leaves independently, including 17,219 for length 17. For lengths 15 and 16 we repeated the full source generation from the sealed CP07 archive without cached row selections. See track/regen07. The tree and packet data require Lean checks before they contribute to a formal theorem.

## Further checks

SunCanonical.criterion shows that H3 can be tested with an explicit universal period. This is a necessary and sufficient test for that specific progression certificate. SunCertificateScope.rows reduces that particular certificate to lengths 17 through 22. The exact LCM answer uses other methods for several of these lengths. See proofs/07_canonical.md.

The fresh kernel replay of all 90 modules in the CP03 SunFinite closure passed. This is historical evidence. The 13 later SunGroup modules export stronger statements and their compiler checks are separate. See track/range02/.

## Audit and priority

The morning input passed 640 checksum comparisons. The three submitted sources matched the head of pull request 403583 at the recorded revision. The length-13 restriction was a mistake in the first independent checker. Applying the original parameter to individual sites restored full coverage. At length 21, 60,787 starts on 435 strides left no missing class among 730,048,140,803,520,000. At 23–49 the new arithmetic replay checked 7,766,262,981 quadruples and all 1,536,365,848 divisors across 148 moduli. For the original article's 50–4,095 argument, separate implementations checked 20,230 schedules and 9,516,925 transitions. The newer formal proof uses different certificates.

Review papers/precedents.md before making any claim. A prior public note by @yxchen-leo proposes the entire half-line for sufficiently large lengths. The present work gives an explicit range and addresses the finite cases. Independent checks here mean separate implementations and reasoning within the same AI environment. There has been no human referee sign-off.

