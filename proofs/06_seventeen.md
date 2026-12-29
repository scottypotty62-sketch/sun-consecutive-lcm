# Length 17 and the prime 13

This is a guide to an alternative to the original 2,825-row period certificate. For proof status use TRACKER.md. The arithmetic evidence and the formal conclusions have different scopes.

## Choosing the block

Write S = 47,185,920. For a target at least 17!, put the center y at an integer nearest n/S. Also consider the center t nearest 2n/S, with slope S/2. Both starts are positive. The distances from the real centers are at most 1/2, so the integer t−2y is in {−1,0,1}. A safe center has residue outside {5,6,7,8} modulo 13. If y fails, then 2y−1, 2y and 2y+1 all succeed. Thus a safe choice always exists.

Equivalently, the start r has residue 1 through 9 modulo 13. Now the only multiple of 13 is at index 13−(r mod 13), between 4 and 12. Its capacity i!(16−i)! contains no factor of 13. That single multiple already carries the full 13-part of the product. All other sites can retain the usual free divisor, while this one uses G/13 instead.

## What this saves

Assign the prime powers for 2, 3, 5, 7 and 11 to sites maximizing the respective valuations. Across the block the product of payments divides 16!. Since even the site for 13 has no factor of 13 in its capacity, this product actually divides 16!/13 = 1,609,445,376,000. The second largest payment is at most 1,275,000 and every payment from the third onward is at most 12,000. The budget for all but the largest can therefore use 1,347,000. The estimates deliberately allow extra terms.

If all five primes have different owners, no payment exceeds 32,768. This permits a five-site schedule. Otherwise a schedule with four occupied positions is available, with more freedom for correcting the two moments. Both direct schedules tolerate the one exceptional site.

## When the first choice fails

The changed block need not be safe. Its ordinary schedule accounts for all six primes. A divisibility state supplies a factor m of one old entry y₀. The new entry is d y₀/m, the new slope is m S₀/d, and S₀ is the actual starting slope. The error from moving the anchor must be charged, and every position is tested as a possible new largest payment.

The other payments use the smaller of two valid bounds for the second largest, namely the maximum price tested at that position and the square-root bound. The cube-root estimate controls the rest. Some choices also force several primes to the new anchor. The resulting lower bound on mass already spent is used only in the schedule parameter that depends on remaining mass.

## What to reproduce

The two initial families are called A and B. The first has 10,389 terminal leaves and the second has 6,830. The 34 trees include both orientations. A separate arithmetic implementation read the generated trees and checked 3,610 direct and 13,609 rescaled leaves. The layout checks for the four direct and 26 rescaled jobs are separate. In particular, the divisibility search cannot by itself prove the existence of a suitable coefficient vector.

Use newcert/seventeen.py to regenerate the Lean input from the two short lists of ratios. SunGate17 defines the executable tests. SunFree17 proves the implication from a safe block certificate. SunActive17 bounds the direct payments. SunMass17 gives the five-site alternative and the sharper bound for a changed block. The main explicit proof obligations are the validity of each tree, the schedule for every job and the implications joining both kinds of construction to the original question.
