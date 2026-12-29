import SunLong

/-!
# A direct statement for comparison with the original question

The first theorem avoids all local definitions, including the definition
of membership in the LCM sumset. The second spells out both conclusions
of the corrected question. The last theorem isolates a finite set of
remaining lengths. It still has a hypothesis at every such length.
-/

open Finset
namespace SunRange

theorem exact_large (k : ℕ) (hk : 4096 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  SunLong.exact_large hk n

open OMA.S_mo_507228_c2

theorem answered (k : ℕ) (hk : 4096 ≤ k) :
    (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n) :=
  ⟨fun n h => (exact_large k hk n).mpr ((SunExact.bound k (by omega)).trans h),
    SunExact.first k,SunExact.first_pos (by omega),exact_large k hk⟩

theorem from_finite (h : ∀ k : ℕ, 3 ≤ k → k < 4096 → SunExact.ExactAt k) :
    Question := by
  intro k hk
  rcases le_or_gt 4096 k with large | small
  · exact answered k large
  have e := h k hk small
  exact ⟨fun n hn => (e n).mpr ((SunExact.bound k hk).trans hn),
    SunExact.first k,SunExact.first_pos (by omega),e⟩

end SunRange
#print axioms SunRange.exact_large
#print axioms SunRange.answered
#print axioms SunRange.from_finite
