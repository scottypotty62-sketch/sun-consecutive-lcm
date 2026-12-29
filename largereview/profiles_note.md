# Dyadic divisor certificates for short lengths

Prepared 29 December 2026 for Scott Patterson with OpenAI Codex.

## Purpose and scope

The profiles supply a rounding estimate at each requested length. The estimate is common to all sites except for the extra distinction at length 18. The associated schedule and its proof belong to the short-length construction in the companion project. See STATUS.md and profile_order.txt for the lengths whose grid proofs are present in this snapshot. The input demands and fields.json include the planned lengths 23–34 even if compilation is still in progress. Lengths 19, 20, 21 and 22 use needs19.json, needs20.json, needs21.json and needs22.json with the same rounding hypotheses.

For each certified grid with modulus F, exponent interval [b,t] and positive integer entries Xⱼ, the theorem gives the following statement. For every integer j between b and t and every rational z in [2ʲ,2ʲ⁺¹] there exists a positive divisor d of F with

$$
d\le z,\qquad X_j z\le (X_j+1)d.
$$

In particular the rounding error is at most z/(Xⱼ+1). The conclusion holds over whole rational intervals. It does not depend on tests at sampled points or on a floating-point logarithm.

## A small list of moduli

Put K = k−1, let G be the common modulus of the main project, and set Fᵢ = lcm(G,i!(K−i)!). For lengths where G has sufficient divisors the list consists of G alone. Otherwise take the distinct Fᵢ that are minimal under divisibility. Every site modulus is a multiple of at least one member of this finite list. This construction gives the following factors multiplying G.

| k | Factors |
|---|---|
| 19 | 5, 14 |
| 20 | 3, 7 |
| 21 | 1 |
| 22 | 2, 7, 15 |
| 23 | 18, 20, 28, 105, 165 |
| 24 | 3, 5 |
| 25 | 3, 7 |
| 26 | 6, 9, 28, 231 |
| 27 | 1 |
| 28 | 1 |
| 29 | 6, 7, 8, 11 |
| 30 | 2, 11 |
| 31 | 8, 22, 77, 84 |
| 32 | 11, 21 |
| 33 | 1 |
| 34 | 7, 13 |

Every listed grid of one length has the same Xⱼ. The inputs in demands_init.json are integer requirements from candidate schedules. The generator stores Xⱼ−1 in consecutive 24-bit fields, using Xⱼ = 1 at any unrequested level between the bottom and top. The separate schedule checker must establish that these bounds suffice. Membership of a supplying grid for each site can be proved via SunProfile.shared in the companion SunFields module. SunProfile.cert20 through SunProfile.cert34 certify the denominator lists, independently of the schedule assumptions.

## Separate profiles at length 18

The enhanced construction at this length seeks to avoid the residues 0, 4 and 13 for the block start modulo 17. The single position divisible by 17 is then interior and distinct from positions 4 and 13. Its coefficient must respect a smaller available modulus. The supplemental data here give two different lists of grids. SunProfile.cert18full uses G. SunProfile.cert18 uses G, 5G/17 and 7G/17 with a common weaker precision requirement, so either of the latter moduli can support the special position. The companion project must establish the site and payment conditions. These profile certificates alone make no assertion about the counts of primes or the existence of a route.

The arrays in needs18.json and needs19.json specify all the corresponding precisions. The keys in needs18.json are 18 and 18full. To regenerate these two lengths, run profile18.py and profile19.py from the working directory described below.

## Proof of coverage

The arithmetic certificates use the SunProfileKernel and SunProfileSound lemmas. At exponent j, measure a target z with coordinate z·2^(H−j), so every level occupies [2^H,2^(H+1)]. The tree covers one small angular interval at a time and keeps an exponent range [a,b] at every node.

* A split by exponent sends the same interval to the two halves of the current exponent range.
* A divisor node gives one positive integer d at level a. The kernel checks that d·2^(b−a) divides F. Thus d·2^(j−a) is a divisor of F for every j from a to b. These divisors have the same angular coordinate d·2^(H−a). The two children cover the remaining targets on the two sides of this point.
* A leaf checks that the two bordering divisors leave no uncovered gap in the relevant sector. It suffices to test the largest Xⱼ in the active exponent range. Boundary cases use the sector endpoints.

The kernel checks every supplied code by reduction. A layer of ordinary lemmas combines adjacent sectors, rescales to the rational interval and proves the stated denominator properties. The Python search chooses integers and has no trusted role. In particular there is no assumption that every possible divisor was enumerated.

## Reproduction

The checked Lean files are named SunMatrix followed by the length for the grid constants, SunSectors followed by the length and part number for the integer proofs, and SunFields followed by the length for the combined theorem. Place the main project and the companion modules SunProfileJoin, SunRebase and SunPairing, with their dependencies, on LEAN_PATH. From this directory run

```sh
while read -r m
do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done < profile_order.txt
```

The .log files retain the printed axiom lists. SunMatrix23 contains only data definitions and its log is empty. For optional witness regeneration in a working copy, put the companion gen_profile.py, gen_net.py and enumerate.py in the sibling directory midreview and run `python3 -B profile_gen.py 23 24` for the two example lengths. This rewrites the corresponding Lean sources and fields.json in the working copy. Each JSON entry has the form [F,b,t,[X_b,...,X_t]]. To regenerate the separate lengths 20, 21 and 22, run profile20.py, profile21.py and profile22.py in that order from the working copy. The file params22.json lists occupancy limit, lower mass percentage, twice the central fraction in percent, exterior steps, minimum inner width, shape parameter, exterior transition percentage and minimum start separation in that order for each candidate multiplier. The file routes22.json contains the full candidate route list. The files for lengths 20 and 21 follow the same conventions. Only the subset chosen by the adaptive proof is needed. No external calculation is used by Lean.


## Exceptional placements

The ordinary proof from SunPairing reserves pairs in the interior after selecting the exterior positions. At length 21 with eight occupied positions this leaves too little width for that counting argument. The supplemental theorem SunSpacing.placement21 handles this case. If the interior cannot furnish two separate adjacent pairs, both extreme adjacent pairs (0,1) and (19,20) must already be free. Take those four sites for the final step. The remainder has at most two adjacent starts, making its span at least twelve. The two remaining extreme sites therefore meet the required exterior width, and the inner pairs follow by nesting.

The additional modules SunPick20, SunSpan20, SunWidths20 and SunPlacement20 prove a general placement lemma for at most twenty sites with at least twelve of them free. It applies when one or two exterior pairs are needed, the minimum terminal separation is two, and the usual count for the nested inner pairs holds. SunPlacement19 applies the same general result at length nineteen. This extra placement statement does not by itself establish any length.

Here is the width argument. The first two and last two free sites form the boundary. Four or more central sites may remain, depending on the number of other pairs needed. If two disjoint adjacent pairs are available wholly off the boundary, reserve those and retain all four extremes. Otherwise, all central starts lie within distance one of each other. There are at least three starts among the full free set. If there is a central start, try to reserve its pair and one disjoint pair. If that fails, all starts lie in a three-position interval, so reserving the two extreme starts removes all central starts. If there is no central start, take any two disjoint adjacent pairs.

In each of these fallback cases, at least one boundary position is used and no adjacent pair remains wholly off the original boundary. Charge each remaining adjacent pair to the lower endpoint if it lies on the left boundary and to the higher endpoint otherwise. The charges are distinct, giving at most three surviving starts. Removing the two surviving extremes leaves at most one possible start. If there were originally N free sites, the spans after reserving the four terminal sites and after the extra two removals are therefore at least 2(N−4)−5 and 2(N−6)−3. These are at least N−1 and N−3 when N≥12. The first two exterior widths are thus sufficient in either case.


## Stronger terminal spacing

SunStrong19 and SunStrong18 give extra choices of the required separation D₀. Write n+1 for the number of free sites used in a test. List those sites in increasing order. Replace a unit gap by 1 and any larger gap by 2. We have encoded all relevant adjacencies by n bits, retaining lower bounds on every span. This is enough because the geometric checks require exact unit gaps only for the two terminal pairs. Every other span test is a lower bound.

The witnesses specify six ranks. The first two identify the starts of two terminal pairs. The next four identify unaffected sites in increasing order. The first and last must be at least n apart, and the middle two at least n−2 apart. Consequently the first exterior pair can use the outermost remaining positions. Then the two middle witnesses are still free, providing enough width for the second exterior pair. Any further interior pairs use the regular nesting argument. SunGapKernel scans batches of encoded witnesses using kernel reduction. SunGapProof and SunGapLift justify the compression and the lifting from ranks to actual positions. SunGapArrange converts the result to the same placement interface as above.

| Length | Free sites used | Masks checked | D₀ guaranteed |
|---|---|---|---|
| 19 | 12 | 2,048 | 3 |
| 19 | 13 | 4,096 | 5 |
| 19 | 14 | 8,192 | 6 |
| 18 | 12 | 2,048 | 4 |
| 18 | 13 | Reuses the 19 test | 5 |

The check allows an impossible mask only after verifying that its minimum span cannot fit in the block. These are direct kernel computations. To regenerate the four lists in a working copy, run `python3 -B gapgen.py` and then `python3 -B gapgen.py 18 11 4`. The packed witness stream uses six four-bit ranks per entry.
