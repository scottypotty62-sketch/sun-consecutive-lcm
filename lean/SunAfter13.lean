import Sun13
import SunTwentyTwo

/-! # Combined exact threshold after the length-13 certificate

All targets are included at every length outside [14,21]. The large
range does not assume the progression certificates at these lengths.
-/

namespace SunAfter13
open Finset OMA.S_mo_507228_c2

theorem short {k : ℕ} (hk : 3 ≤ k) (lo : k ≤ 13) : SunExact.ExactAt k := by
  rcases lo.eq_or_lt with e|u
  · subst k
    exact SunExact.from_cover (by decide) SunThirteen.cover
  · exact SunDozen.short hk (by omega)

theorem proved {k : ℕ} (hk : 3 ≤ k) (h : k ≤ 13 ∨ 22 ≤ k) :
    SunExact.ExactAt k := by
  rcases h with l|u
  · exact short hk l
  · exact SunTwentyTwo.proved hk (Or.inr u)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h : k ≤ 13 ∨ 22 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h n

theorem remaining (h : ∀ k, 14 ≤ k → k ≤ 21 → SunExact.ExactAt k) :
    Question := by
  apply SunTwentyTwo.remaining
  intro k lo hi
  rcases le_or_gt k 13 with a|b
  · exact short (by omega) a
  exact h k b hi

theorem using_covers (h : ∀ k, 14 ≤ k → k ≤ 22 → SunRows.Cover k) :
    OMA.R_mo_507228_c2_R2.H3 := by
  apply SunDozen.complete
  intro k lo hi
  rcases lo.eq_or_lt with e|u
  · subst k
    exact SunThirteen.cover
  exact h k u hi

end SunAfter13
#print axioms SunAfter13.formula
#print axioms SunAfter13.remaining
#print axioms SunAfter13.using_covers
