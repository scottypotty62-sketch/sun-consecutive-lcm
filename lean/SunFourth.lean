import SunLocks
import SunRangeUpper
import SunProgress

/-!
# The original structured hypothesis H4 and its consequences

The three constituent intervals certify blocks for all sufficiently
large sums at each length, in the exact form of H4. No hypothesis about
H3 is needed for the large-length statements. Together with the existing
twelve cases this leaves ten lengths for the original question.
-/

namespace SunFourth
open Finset OMA.S_mo_507228_c2 OMA.R_mo_507228_c2_R2

theorem blocks {k : ℕ} (hk : 23 ≤ k) : SunExact.BlockAt k := by
  rcases le_or_gt k 32 with l|l
  · exact SunLocks.early hk l
  rcases le_or_gt k 49 with u|u
  · exact SunCases.upper l u
  exact SunKeep.blocks u

theorem verified : H4 := SunExact.by_blocks (fun _ hk => blocks hk)

theorem exactAt {k : ℕ} (hk : 23 ≤ k) : SunExact.ExactAt k :=
  SunExact.from_blocks (by omega) (blocks hk)

theorem explicit (k : ℕ) (hk : 23 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  exactAt hk n

theorem answered (k : ℕ) (hk : 23 ≤ k) :
    (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n) :=
  ⟨fun n h => (exactAt hk n).mpr ((SunExact.bound k (by omega)).trans h),
    SunExact.first k,SunExact.first_pos (by omega),exactAt hk⟩

theorem using_H3 (h : H3) : Question := SunExact.conditional h verified

theorem using_covers (h : ∀ k, 13 ≤ k → k ≤ 22 → SunRows.Cover k) : Question :=
  using_H3 (SunDozen.complete h)

theorem ten_remaining (h : ∀ k, 13 ≤ k → k ≤ 22 → SunExact.ExactAt k) :
    Question := by
  apply SunProgress.conditional
  intro k hk _
  rcases le_or_gt k 12 with a|a
  · exact SunDozen.short (by omega) a
  rcases le_or_gt k 22 with b|b
  · exact h k a b
  · exact exactAt b

end SunFourth
#print axioms SunFourth.blocks
#print axioms SunFourth.verified
#print axioms SunFourth.explicit
#print axioms SunFourth.answered
#print axioms SunFourth.ten_remaining
