import SunMaskCheck
import SunPackRange

/-! # Soundness of the stored divisor masks -/

namespace SunPack
set_option maxHeartbeats 1000000

private theorem tileSound {F n e start i : ℕ} {place : ℕ → ℕ}
    (yes : (tiles F n place e start).testBit i = true) :
    ∃ x, 0 < x ∧ x < n ∧ x ∣ F ∧ i=13*place x := by
  induction e generalizing start with
  | zero =>
    rw [tiles] at yes
    split at yes
    · rename_i h
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at yes
      exact ⟨start,h.1,h.2.1,Nat.dvd_of_mod_eq_zero h.2.2,yes.symm⟩
    · simp at yes
  | succ e ih =>
    rw [tiles,Nat.testBit_or,Bool.or_eq_true] at yes
    exact yes.elim (fun h => ih h) (fun h => ih h)

theorem laneOnes_eq (n : ℕ) : laneOnes n = pack n (fun _ => 1) := by
  have e : 8191 * pack n (fun _ => 1) + 1 = 8192^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [unpack,pow_succ,← ih]
      ring
  unfold laneOnes
  rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul,show 2^13=(8192 : ℕ) by decide,← e,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

private theorem selectLane (n i : ℕ) :
    (laneOnes n).testBit (13*i) = decide (i<n) := by
  have h := test (n := n) (i := i) (f := fun _ => 1)
    (fun _ => by decide) (show 0 < 13 by decide)
  rw [laneOnes_eq]
  simpa using h

theorem ofMaskCheck {p : Plan} (yes : maskCheck p = true) : Good p := by
  unfold maskCheck at yes
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨len,forward⟩,reverse⟩,pad⟩,mask⟩ := yes
  refine ⟨⟨len,?_,?_,?_⟩,?_⟩
  · rw [pad,laneOnes_eq]
    unfold bias pack
    rw [Finset.mul_sum]
    simp only [one_mul]
  · intro i h
    rw [forward] at h
    obtain ⟨x,hx,hn,hd,he⟩ := tileSound h
    exact ⟨x,he,hn,hx,hd⟩
  · intro i h
    rw [reverse] at h
    obtain ⟨y,hy,hn,hd,he⟩ := tileSound h
    exact ⟨y,by omega,hy,hd⟩
  · intro a lo hi
    rw [mask,Nat.testBit_xor,selectLane,selectLane]
    simp [show a < p.U+1 by omega,show ¬a<p.L by omega]

theorem good23 : Good plan23 := ofMaskCheck test23
theorem good32 : Good plan32 := ofMaskCheck test32

#print axioms SunPack.good23
#print axioms SunPack.good32
end SunPack
