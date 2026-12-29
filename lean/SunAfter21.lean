import SunAfter13
import SunJoin21

/-! # The exact threshold through 13 and from 21 onward -/
namespace SunAfter21
open Finset OMA.S_mo_507228_c2

theorem proved {k : ℕ} (hk : 3 ≤ k) (h : k ≤ 13 ∨ 21 ≤ k) :
    SunExact.ExactAt k := by
  rcases h with l|u
  · exact SunAfter13.short hk l
  · rcases u.eq_or_lt with e|v
    · subst k
      exact SunExact.from_blocks (by decide) SunAdjust21.at21
    exact SunTwentyTwo.proved hk (Or.inr v)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h : k ≤ 13 ∨ 21 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h n

theorem remaining (h : ∀ k, 14 ≤ k → k ≤ 20 → SunExact.ExactAt k) :
    Question := by
  apply SunAfter13.remaining
  intro k lo hi
  rcases le_or_gt k 20 with a|b
  · exact h k lo a
  exact proved (by omega) (Or.inr b)

end SunAfter21
#print axioms SunAfter21.formula
#print axioms SunAfter21.remaining
