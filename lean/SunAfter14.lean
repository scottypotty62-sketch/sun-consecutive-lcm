import SunAfter20
import SunComplete14

/-! # The exact threshold through 14 and from 20 onward -/
namespace SunAfter14
open Finset OMA.S_mo_507228_c2

theorem atLength : SunExact.ExactAt 14 :=
  SunExact.from_cover (by decide) SunCheck14.cover

theorem proved {k : ℕ} (hk : 3 ≤ k) (h : k ≤ 14 ∨ 20 ≤ k) :
    SunExact.ExactAt k := by
  by_cases e : k = 14
  · subst k
    exact atLength
  exact SunAfter20.proved hk (by omega)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h : k ≤ 14 ∨ 20 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h n

theorem remaining (h : ∀ k, 15 ≤ k → k ≤ 19 → SunExact.ExactAt k) :
    Question := by
  apply SunAfter20.remaining
  intro k lo hi
  by_cases e : k = 14
  · subst k
    exact atLength
  exact h k (by omega) (by omega)

end SunAfter14
#print axioms SunAfter14.formula
#print axioms SunAfter14.remaining
