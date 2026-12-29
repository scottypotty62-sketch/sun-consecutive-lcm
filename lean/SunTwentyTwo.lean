import SunFourth
import SunJoin22

/-!
# The exact threshold through 12 and from 22 onward

Length 22 is supplied by the direct block argument. It does not require
a proof of the original residue period of H3. The conclusion applies to
every target integer, with no large-target assumption.
-/

namespace SunTwentyTwo
open Finset OMA.S_mo_507228_c2

theorem blocks {k : ℕ} (hk : 22 ≤ k) : SunExact.BlockAt k := by
  rcases hk.eq_or_lt with e|u
  · subst k
    exact SunAdjust22.at22
  exact SunFourth.blocks u

theorem proved {k : ℕ} (hk : 3 ≤ k) (h : k ≤ 12 ∨ 22 ≤ k) :
    SunExact.ExactAt k := by
  rcases h with l|u
  · exact SunDozen.short hk l
  · exact SunExact.from_blocks hk (blocks u)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h : k ≤ 12 ∨ 22 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h n

theorem remaining (h : ∀ k, 13 ≤ k → k ≤ 21 → SunExact.ExactAt k) :
    Question := by
  apply SunFourth.ten_remaining
  intro k lo hi
  rcases le_or_gt k 21 with a|b
  · exact h k lo a
  exact proved (by omega) (Or.inr b)

end SunTwentyTwo
#print axioms SunTwentyTwo.blocks
#print axioms SunTwentyTwo.formula
#print axioms SunTwentyTwo.remaining
