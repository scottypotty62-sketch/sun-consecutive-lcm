import SunFifty
import SunRemaining
/-!
# A single range statement and a finite sufficient condition

The missing witness checks here are for lengths 12 through 49.
They do not limit the scope in n of the first statement.
-/
namespace SunProgress
open Finset OMA.S_mo_507228_c2

theorem extremes (k : ℕ) (hk : 3 ≤ k) (e : k ≤ 11 ∨ 50 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  rcases e with low|high
  · exact SunExact.short hk low n
  · exact SunFifty.exactAt high n

theorem conditional (h : ∀ k, 12 ≤ k → k < 50 → SunExact.ExactAt k) :
    Question := by
  apply SunRange.from_finite
  intro k hk _
  rcases le_or_gt k 11 with low|mid
  · exact SunExact.short hk low
  rcases lt_or_ge k 50 with hm|hm
  · exact h k mid hm
  · exact SunFifty.exactAt hm

theorem finite (h : ∀ k : Fin 50, 12 ≤ k.val → SunRemaining.Box k.val) : Question :=
  conditional (fun k hk hl => SunRemaining.from_box (by omega) (h ⟨k,hl⟩ hk))

end SunProgress
#print axioms SunProgress.extremes
#print axioms SunProgress.conditional
#print axioms SunProgress.finite
