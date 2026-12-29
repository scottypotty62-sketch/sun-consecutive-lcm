import SunFinite
import SunMid
import SunRange

/-!
# Every length at least 50

The first theorem unites three independent ranges. The displayed
formula uses no local definitions. The final statement explicitly
records both parts of Sun's question for the full range k ≥ 50.
-/
open Finset OMA.S_mo_507228_c2

namespace SunFifty
theorem exactAt {k : ℕ} (hk : 50 ≤ k) : SunExact.ExactAt k := by
  rcases le_or_gt k 300 with small|large
  · exact SunFinite.full hk small
  rcases lt_or_ge k 4096 with mid|high
  · exact SunMid.exact_mid large mid
  · exact SunLong.exact_large high

theorem explicit (k : ℕ) (hk : 50 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  exactAt hk n

theorem answered (k : ℕ) (hk : 50 ≤ k) :
    (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n) :=
  ⟨fun n h => (exactAt hk n).mpr ((SunExact.bound k (by omega)).trans h),
    SunExact.first k,SunExact.first_pos (by omega),exactAt hk⟩
end SunFifty
#print axioms SunFifty.exactAt
#print axioms SunFifty.explicit
#print axioms SunFifty.answered
