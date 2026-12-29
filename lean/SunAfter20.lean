import SunAfter21
import SunJoin20

/-! # The exact threshold through 13 and from 20 onward -/
namespace SunAfter20
open Finset OMA.S_mo_507228_c2

theorem atLength : SunExact.ExactAt 20 :=
  SunExact.from_blocks (by decide) SunAdjust20.at20

theorem proved {k : ℕ} (hk : 3 ≤ k) (h : k ≤ 13 ∨ 20 ≤ k) :
    SunExact.ExactAt k := by
  by_cases e : k = 20
  · subst k
    exact atLength
  exact SunAfter21.proved hk (by omega)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h : k ≤ 13 ∨ 20 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h n

theorem remaining (h : ∀ k, 14 ≤ k → k ≤ 19 → SunExact.ExactAt k) :
    Question := by
  apply SunAfter21.remaining
  intro k lo hi
  by_cases e : k = 20
  · subst k
    exact atLength
  exact h k (by omega) (by omega)

end SunAfter20
#print axioms SunAfter20.formula
#print axioms SunAfter20.remaining
