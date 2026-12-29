# The precise scope of the residue test

For positive k let L(x) denote the least common multiple of 1 through x. Set B = (k−1)!, P = L(k) and W = L(B)P. The theorem SunCanonical.canonical shows that the original progression cover at k is equivalent to the following fixed finite test.

For every residue z modulo W, choose coefficients a satisfying the original positivity and cap divisibility conditions, with sum S at most B. Let Z be the sum of i times aᵢ over zero-based indices. Choose R modulo P satisfying the original guard at period P and z congruent to SR + Z modulo SP. The coefficients and R may vary with z.

## Why the period can be fixed

Start with an arbitrary valid progression cover. For every n at least k!, lift its selected row to an actual positive start r. Indeed Z is at most (k−1)S, strictly below kS, which is at most k!. The row congruence therefore gives a positive integral quotient (n−Z)/S with the prescribed start residue. If a highest prime power up to k for a prime below k divides r+i, its gcd with the row period divides the prescribed residue plus i. The row guard then forces the full cap exponent into aᵢ. This proves the strict condition in SunCanonical.lift.

Now use n = k! W + z. Since S divides L(B), SP divides W. Reducing r modulo P preserves all the prime power tests because those powers divide P. Reducing the equation modulo SP gives the required fixed row. Conversely these fixed rows are valid cover rows with common period W. This proves both directions without enumerating W.

## What this gives us

The proof removes the unknown period from H3. W is enormous and direct enumeration is impractical. A failure of this test would obstruct that particular certificate strategy. It would not disprove the LCM conjecture, which allows representations outside the strict guard and sum bound. Likewise a direct proof of the requested representations need not establish H3.
