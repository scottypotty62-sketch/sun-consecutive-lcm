# What the proof establishes

For every integer k ≥ 3, choose exactly k positive integers. Repetitions are allowed. Require their least common multiple to equal the product of k consecutive positive integers, starting wherever you like. Which totals can the chosen integers have?

**Every total from the known minimum onward occurs. There are no gaps.** In particular every total at least 2ᵏ − 2 occurs. The statement concerns the least common multiple. Requiring the chosen integers themselves to have a prescribed product is a separate question.

## Why the minimum is forced

Every product of k consecutive positive integers is a multiple of k!. Therefore its least common multiple representation must include, among its entries, a multiple of each prime power in the factorization of k!. Assign each prime power to one entry divisible by it. If several go to the same entry, that entry must be at least their product, since the prime powers are pairwise coprime. The inequality xy − 1 ≥ (x − 1) + (y − 1) shows that combining them cannot save anything over giving each its own place. The k places cost at least one each. Replacing one unit by each required prime power gives the lower bound, and this very list attains it.

## The last length verified

At k = 16 take 32,768, 729, 125, 49, 11 and 13, plus ten copies of 1. The sum is 33,705. Their least common multiple is 16!, the product from 1 to 16. Therefore 33,704 is impossible, while 33,705 is attainable. The full theorem adds every integer above 33,705, including all the numbers below Sun's proposed threshold of 65,534 that are above the minimum.

## Why checking finitely many things can settle infinitely many sums

Fixing the start at 1 gives a long initial interval. To go further we vary the starting point. In one part of the proof an entry has the form aᵢ(r+i) with i starting at zero. The sum is S r + Z, where S is the sum of the multipliers and Z is their index-weighted sum. Moving r by a permitted period P increases the sum by S P. A single checked row can therefore certify infinitely many sums. Two separate obligations matter here. The divisibility rules must give the exact LCM, and the start recovered from a target must be positive. A table of residues alone would miss the second issue.

Other ranges use adjustable blocks. The proof reserves some entries to carry the prime powers required for the LCM. It uses other entries to correct the total without losing those divisibility properties. The large-length proof shows this construction always has enough room. The special lengths near the boundary need separate arguments. The check for length 16 finished last because of its 1,220 local rows and the proof connecting them to the full period.

## Evidence and limits

Lean 4.33.1 accepted the combined theorem locally. We checked the same result against a fresh copy of the corrected problem statement. This gives evidence about the exact formal proposition. It does not imply that every step in a different paper proof or every earlier sufficient condition was formalized. For example, the formal proof at lengths 17–22 uses a different route from the arithmetic tables. The formal development, article and computational replays all received AI assistance. An external clean rebuild and mathematical review remain desirable.

Prior work already gives the minimum, several small cases and substantial interval results. A public note by @yxchen-leo proposes coverage for all sufficiently large lengths. The main contribution under review here is the proof for every length with the finite ranges included. We make no priority claim.
