import SunRankCount
import TailAPI

/-!
# Ranked exterior capacity with two alternative tests

Use the cap shared by all end sites, or use the product bound on losses.
The choice is independent at each rank.
-/
open Finset SunLong SunStart
namespace SunRank
variable {k r a L s : ℕ} {J : ℕ → Fin k} {D : ℕ → ℕ}

def Tests (k L s : ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, j < s → D j ≤ (L-1).factorial*(k-L).factorial ∨
    ∃ t : ℕ, k ≤ t ∧ E k L ≤ t^(L-k.primeCounting'-j) ∧ D j*t ≤ (k-1).factorial

theorem one_end (hr : 0 < r) (mx : Maxima r J) (half : 2*L ≤ k)
    (wide : s + k.primeCounting' ≤ L) (tests : Tests k L s D)
    (ed : a = 0 ∨ a = k-L) (j : ℕ) (hj : j < s) :
    j < ((Ico a (a+L) \ occupied J).filter (fun i => D j ≤ available k r i)).card := by
  have stop : a+L ≤ k := by omega
  rcases tests j hj with low|⟨t,ht,he,hd⟩
  · let I := Ico a (a+L)
    let S := I \ occupied J
    have hc : S.card + (I ∩ occupied J).card = L := by
      rw [show S.card + (I ∩ occupied J).card = I.card from card_sdiff_add_card_inter I (occupied J)]
      dsimp only [I]
      rw [Nat.card_Ico]
      omega
    have nb : (I ∩ occupied J).card ≤ k.primeCounting' :=
      le_trans (Nat.le_add_left _ _) (missing I J)
    apply lt_of_lt_of_le (show j < S.card by omega)
    apply card_le_card
    intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
    refine mem_filter.mpr ⟨hi,low.trans ?_⟩
    let x : Fin k := ⟨i, by omega⟩
    have bound : SunBlock.cap x ≤ available k r i := by
      rw [avail_eq r x]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos _))
        (SunDefects.cap_dvd x)
    apply le_trans _ bound
    change _ ≤ i.factorial*(k-1-i).factorial
    rw [show k-L = k-1-(L-1) by omega]
    rcases ed with h|h
    · exact opposite_bound (by omega) (by omega)
    · have b := opposite_bound (n := k-1) (h := k-1-i) (i := L-1) (by omega) (by omega)
      rw [show k-1-(k-1-i) = i by omega,Nat.mul_comm (k-1-i).factorial] at b
      exact b
  · exact rank hr mx stop (by omega) ht he hd

theorem enough (hr : 0 < r) (mx : Maxima r J) (half : 2*L ≤ k)
    (wide : s + k.primeCounting' ≤ L) (tests : Tests k L s D) :
    SunTail.Enough k L s r (occupied J) D := by
  intro j hj
  have a := one_end hr mx half wide tests (a := 0) (Or.inl rfl) j hj
  have b := one_end hr mx half wide tests (a := k-L) (Or.inr rfl) j hj
  rw [Nat.zero_add,Nat.Ico_zero_eq_range] at a
  rw [Nat.sub_add_cancel (by omega : L ≤ k)] at b
  exact ⟨a,b⟩
end SunRank
#print axioms SunRank.enough
