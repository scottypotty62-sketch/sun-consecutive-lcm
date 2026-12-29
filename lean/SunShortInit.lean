import SunSmaller
import SunInitial

/-!
# Initialization for the tighter finite schedules

Use a dyadic upper cap and a wider symmetric region with radius k/20.
All estimates also apply at k = 50 without rounding the constants.
-/
namespace SunInitial
open Finset

theorem cap {S q : ℕ} (q1 : 1 ≤ q) (q2 : q ≤ 31) (dvd : (Icc 1 31).lcm id ∣ S) :
    ∃ d : ℕ, d ∈ [1,2,4,8,16] ∧ S/q ≤ S/d ∧ 16*(S/d) ≤ 31*(S/q) := by
  have table : ∀ a : Fin 32, 1 ≤ a.val →
      ∃ d ∈ ([1,2,4,8,16] : List ℕ), 1 ≤ d ∧ d ≤ a.val ∧ 16*a.val ≤ 31*d := by
    decide +kernel
  obtain ⟨d,mem,dl,dh,quot⟩ := table ⟨q, by omega⟩ q1
  change d ≤ q at dh
  change 16*q ≤ 31*d at quot
  have sq := Nat.mul_div_cancel' ((Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨q1,q2⟩)).trans dvd)
  have le := dh.trans q2
  have sd := Nat.mul_div_cancel' ((Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨dl,le⟩)).trans dvd)
  change q * (S / q) = S at sq
  change d * (S / d) = S at sd
  refine ⟨d,mem,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le dl).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ dh).trans sq.le
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos q1 dl)
    calc
      (q*d)*(16*(S/d)) = 16*q*(d*(S/d)) := by ring
      _ ≤ 31*d*(q*(S/q)) := by rw [sd,sq]; exact Nat.mul_le_mul_right _ quot
      _ = _ := by ring

theorem short_bounds {k n r s T b c : ℕ} (hk : 50 ≤ k) (small : 32*b ≤ s)
    (t : 96*T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    20*(s*r)+20*c+20*(T/2)+10*(k*(s-b)) ≤ 20*n+k*(s-b) ∧
    20*n ≤ 20*(s*r)+20*c+20*(T/2)+11*(k*(s-b)) := by
  have k₁ : 50*s ≤ k*s := Nat.mul_le_mul_right _ hk
  have k₂ : 32*(k*b) ≤ k*s := by
    rw [← Nat.mul_assoc,Nat.mul_comm 32,Nat.mul_assoc]
    exact Nat.mul_le_mul_left k small
  have k₃ : k*(s-b) = k*s-k*b := Nat.mul_sub k s b
  rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at lo
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at hi
  omega

theorem short {k n r s A T b c : ℕ} (hk : 50 ≤ k) (small : 32*b ≤ s)
    (t : 96*T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) (sA : s ≤ A) (As : 16*A ≤ 31*s) :
    SunSchedule.Inside ⟨A,(k:ℚ)/2,(k:ℚ)/20⟩ (s-b)
      ((n:ℤ) - ↑(s*r) - ↑c - ↑(T/2 : ℕ)) := by
  obtain ⟨u,v⟩ := short_bounds hk small t c0 lo hi
  refine ⟨show A ≤ 2*(s-b) by omega, (Nat.sub_le _ _).trans sA, ?_⟩
  have hu : 20*(↑(s*r) : ℚ)+20*c+20*↑(T/2 : ℕ)+10*(k*↑(s-b : ℕ)) ≤
      20*(n:ℚ)+k*↑(s-b : ℕ) := by exact_mod_cast u
  have hv : 20*(n:ℚ) ≤ 20*(↑(s*r) : ℚ)+20*c+20*↑(T/2 : ℕ)+11*(k*↑(s-b : ℕ)) := by
    exact_mod_cast v
  dsimp only
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hv]⟩

end SunInitial
#print axioms SunInitial.cap
#print axioms SunInitial.short
