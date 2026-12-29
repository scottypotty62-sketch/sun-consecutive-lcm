# Choosing a start without enumerating the entire modulus

Scott Patterson with OpenAI Codex, technical note, December 29, 2026.

## Statement and provenance

This note explains the new decisions at lengths 23 through 32. The block method, local layout strategy and candidate scales come from the working article and the sources identified in that article. The binary trees are an alternative to checking the uncompressed valuation cases one by one. Each tree still needs proofs that its options work. Those proofs are supplied by SunRoute23 through SunRoute32 and connected by SunJoin23 through SunJoin32. The 10 results are unconditional. The threshold range is handled separately, as in SunIndependent.

## What changes when we move the starting point

Fix a prospective slope S, the sum of all coefficients. Write K = k−1. For each prime below k, choose a position at which the valuation is maximal. Call it the owner of that prime. Its coefficient must absorb the p-part of the capacity i!(K−i)!. The same position can own several primes. All the resulting payments multiply to a divisor of K!. In particular at most one payment can exceed the square root of K!, and at most two can exceed the cube root. For the total payment we may therefore use the largest payment plus a square root and the number of primes times a cube root. The proof rounds these quantities upward where necessary. This also bounds the displacement of the weighted sum from the central position.

Begin at the nearest feasible block to the centered target, choosing owners as close to the center as possible when valuations tie. Look at the site i with the largest payment. Its entry y is the starting point plus i. For each prime keep a known dividing power and optionally a known nondividing power of y. These are the only questions asked about the actual target. Given this information, some primes can be ruled out at i. In particular, if a tied neighbor a power H away would be preferred, the prime can belong to i only if pH divides y. The proof uses this observation even for H below the greatest available power.

When that bound on the largest payment is good enough, keep the block. Otherwise choose an integer m dividing y and a site j near the new center. Make y/m the entry at j and multiply the slope by m. The new target error can be bounded by the old error and the displacement of i and j. A prime whose known dividing power in y survives division at a power larger than every available distance from j has its owner forced to j. Forcing several owners together reduces the number of occupied positions. At a tie in the second block we prefer any other maximizing site to the selected anchor. At each possible site compute an upper bound for what the new largest payment could be. SunJump checks all sites, without assuming that the largest payment stays at j.

## Counting a proof

Each decision is either a checked leaf or a divisibility test with both child proofs. Missing tests cause no logical problem because an earlier leaf must give a uniform proof on that entire branch. The 275 starting positions at lengths 23 through 32 require 5,794 binary tests, 2,560 leaves retaining the initial block and 3,509 leaves selecting a new start. This is 6,069 leaves altogether. The count is obtained directly by counting constructors in the generated SunBranch files for those lengths. Counting leaves is a description of this certificate, not a claim of minimality.

For every allowed pair (scale, occupied count), a separate Local result verifies a construction under the quoted mass and displacement bounds, uniformly in the occupied sites. The local proofs are independent of the numerical data used to grow a tree. A false leaf would fail its own test. A missing local result would leave a Jobs obligation. The global proof requires both. See midreview/REDUCTION.md and the profile files in largereview/ for the other half of the construction.

## Extensions below 23

The ordinary proof of H4 starts at 23. Extending the same construction to a shorter length can settle that length in the original question without furnishing the particular fixed-period witness requested by H3. We therefore record both properties separately.

At length 22, asking all the questions about each small prime in order shrinks an exploratory 6,334-leaf tree to 1,982 leaves with 22 required scales. At 21, a central site with both neighbors nine places away can own 3 only if 27 divides its entry. Indeed, that entry is a multiple of 9, and one of the entry and those two neighbors is a multiple of 27. The maximal valuation has at least the same power. This extra restriction is proved by SunAdjust.both_sides. See the tracker for whether each entire extension has been checked.

## Allowing rational ratios

The first integer rescaling works even when its denominator in lowest terms is greater than one, provided that denominator divides the base slope. Let the old and new slopes be d S and m S. If m divides d y, put d y / m at the new position j. Write i for the old position and K for the last position. The new doubled error in units of S is bounded by d + |m(2j−K)−d(2i−K)|. This follows by substituting both expressions for the anchor and applying the triangle inequality. The condition that this is less than m K also ensures a positive new start in the target range. See SunAdjust.rationalBlock.

Multiplying the old anchor by d gives additional known divisibility. SunAdjust.boost_live proves the update of both lower and upper tests. This gives additional choices of the number of occupied sites even when the numerator alone would not suffice. At length 19 one useful ratio is 7/3. It permits the new anchor to gain a factor of 3 while shedding one 7. At this checkpoint the method is under examination. It is independent of the completed result above length 21.
