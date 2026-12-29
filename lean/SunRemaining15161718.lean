import SunAfter14
import SunJoin19

/-! # Exact coverage of positive sums with a consecutive-product LCM

The equality below is the full set equality, including the lower endpoint.
There is no assumption about the product of the summands.
-/
namespace SunRemaining15161718
open Finset OMA.S_mo_507228_c2

theorem proved {k : ℕ} (hk : 3 ≤ k) (h15 : k ≠ 15) (h16 : k ≠ 16) (h17 : k ≠ 17) (h18 : k ≠ 18) : SunExact.ExactAt k := by
  by_cases e19 : k = 19
  · subst k
    exact SunExact.from_blocks (by decide) SunAdjust19.at19
  exact SunAfter14.proved hk (by omega)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h15 : k ≠ 15) (h16 : k ≠ 16) (h17 : k ≠ 17) (h18 : k ≠ 18) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h15 h16 h17 h18 n

theorem remaining (at15 : SunExact.ExactAt 15) (at16 : SunExact.ExactAt 16) (at17 : SunExact.ExactAt 17) (at18 : SunExact.ExactAt 18) : Question := by
  apply SunAfter14.remaining
  intro k lo hi
  by_cases h15 : k = 15
  · subst k
    exact at15
  by_cases h16 : k = 16
  · subst k
    exact at16
  by_cases h17 : k = 17
  · subst k
    exact at17
  by_cases h18 : k = 18
  · subst k
    exact at18
  exact proved (by omega) h15 h16 h17 h18

end SunRemaining15161718
#print axioms SunRemaining15161718.formula
#print axioms SunRemaining15161718.remaining
