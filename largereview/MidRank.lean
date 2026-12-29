import MidScalar
import TailStatement
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A bound on discarded sites for medium lengths

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The same threshold is used at both ends. A sufficient number
of sites survive the global product bound, so this range needs
no sharper order statistic for individual exterior pairs.
-/

namespace SunMid
open SunLong SunStart SunTail Finset

set_option maxHeartbeats 650000
variable {k r i P : ℕ} {b : Band}

theorem mid_capacity (_hk : 301 ≤ k) (hi : b.s ≤ i) :
    need k b i ≤ (k/2).factorial*(k-1-k/2).factorial := by
  rw [need,if_neg hi.not_gt]
  have w := Nat.mul_le_mul_right ((k/2).factorial * (k-1-k/2).factorial)
    (Nat.choose_le_two_pow (k-1) (k/2))
  rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega : k/2 ≤ k-1),
    Nat.mul_comm (2^(k-1))] at w
  apply Nat.le_of_mul_le_mul_right _ (by exact Nat.pow_pos (by decide : 0 < 2) (n:=k-1))
  exact (Nat.div_mul_le_self _ _).trans w

def missed (k r : ℕ) (b : Band) :=
  (range k).filter fun j => 2^(b.R-78) < loss k r j

theorem few (hr : 0 < r) (budget : M k < 2^b.N)
    (cut : b.N ≤ (b.R-78)*(b.L-P-b.s+1)) :
    (missed k r b).card ≤ b.L-P-b.s := by
  let E := missed k r b
  have dvd := (prod_dvd_prod_of_subset E (range k) (loss k r) (filter_subset ..)).trans
    (all_losses k hr)
  have a : (2^(b.R-78)) ^ E.card < 2^b.N := by
    calc
      _ = ∏ _i ∈ E, 2^(b.R-78) := by rw [prod_const]
      _ ≤ ∏ i ∈ E, loss k r i := prod_le_prod' (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ M k := Nat.le_of_dvd (Nat.factorial_pos _) dvd
      _ < _ := budget
  rw [← pow_mul] at a
  have w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp a
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (w.trans_le cut))

theorem end_good (budget : M k < 2^b.N) (hr : 0 < r)
    (j : ℕ) (hj : j < b.s)
    (cut : b.N ≤ (b.R-78)*(b.L-P-b.s+1)) (wide : P+b.s ≤ b.L)
    {F : Finset ℕ} (cf : F.card ≤ P) (T : Finset ℕ)
    (ct : T.card = b.L) (inside : ∀ i ∈ T, i < k) :
    j < ((T \ F).filter (fun i => need k b j ≤ available k r i)).card := by
  let E := missed k r b
  have n : E.card ≤ b.L-P-b.s := few hr budget cut
  have cap : b.s ≤ (T \ (F ∪ E)).card := by
    refine le_trans ?_ (le_card_sdiff ..)
    have w := card_union_le F E
    omega
  refine hj.trans_le (cap.trans (card_le_card ?_))
  intro i hi
  simp only [mem_sdiff,mem_union,not_or] at hi
  obtain ⟨it,nf,ne⟩ := hi
  have ik := inside i it
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨it,nf⟩,?_⟩
  have small : loss k r i ≤ 2^(b.R-78) := by
    by_contra bad
    exact ne (mem_filter.mpr ⟨mem_range.mpr ik, Nat.lt_of_not_ge bad⟩)
  have eq : available k r i * loss k r i = M k := Nat.mul_div_cancel' (avail_dvd r ik)
  rw [need,if_pos hj]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=b.R-78))
  exact (Nat.div_mul_le_self (M k) _).trans
    (eq.symm.le.trans (Nat.mul_le_mul_left _ small))

theorem enough (hr : 0 < r) (J : ℕ → Fin k)
    (small : b.L ≤ k) (budget : M k < 2^b.N)
    (cut : b.N ≤ (b.R-78)*(b.L-P-b.s+1)) (wide : P+b.s ≤ b.L)
    (pk : k.primeCounting' ≤ P) :
    Enough k b.L b.s r (occupied J) (need k b) := by
  have cf : (occupied J).card ≤ P := by
    unfold occupied
    refine card_image_le.trans ?_
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact pk
  intro j hj
  exact ⟨end_good budget hr j hj cut wide cf (range b.L)
      (card_range _) (fun _ hi => (mem_range.mp hi).trans_le small),
    end_good budget hr j hj cut wide cf (Ico (k-b.L) k)
      (by rw [Nat.card_Ico]; omega) (fun _ hi => (mem_Ico.mp hi).2)⟩

#print axioms SunMid.mid_capacity
#print axioms SunMid.enough
end SunMid
