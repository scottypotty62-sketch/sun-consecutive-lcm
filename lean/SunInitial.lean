import SunSchedule
/-!
# The first residual for the alternative uniform large-length argument

Twice the total being represented is within one slope of the centered
block. Paying the baselines, their moments, and the central correction
therefore leaves a residual inside a single symmetric region.
-/
namespace SunInitial

theorem bounds {k n r s T b c : ℕ} (hk : 4096 ≤ k) (small : 256*b ≤ s)
    (t : T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    200*(s*r)+200*c+200*(T/2)+100*(k*(s-b)) ≤ 200*n+k*(s-b) ∧
    200*n ≤ 200*(s*r)+200*c+200*(T/2)+101*(k*(s-b)) := by
  have k₁ : 4096*s ≤ k*s := Nat.mul_le_mul_right _ hk
  have k₂ : 256*(k*b) ≤ k*s := by
    rw [← Nat.mul_assoc,Nat.mul_comm 256,Nat.mul_assoc]
    exact Nat.mul_le_mul_left k small
  have k₃ : k*(s-b) = k*s-k*b := Nat.mul_sub k s b
  rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at lo
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_comm r s] at hi
  omega

theorem inside {k n r s T b c : ℕ} (hk : 4096 ≤ k) (small : 256*b ≤ s)
    (t : T ≤ s) (c0 : c ≤ k*b) (lo : (2*r+k-1)*s ≤ 2*n)
    (hi : 2*n ≤ (2*r+k+1)*s) :
    SunSchedule.Inside ⟨s,(k:ℚ)/2,(k:ℚ)/200⟩ (s-b)
      ((n:ℤ) - ↑(s*r) - ↑c - ↑(T/2 : ℕ)) := by
  obtain ⟨u,v⟩ := bounds hk small t c0 lo hi
  refine ⟨show s ≤ 2*(s-b) by omega, Nat.sub_le _ _, ?_⟩
  have hu : 200*(↑(s*r) : ℚ)+200*c+200*↑(T/2 : ℕ)+100*(k*↑(s-b : ℕ)) ≤
      200*(n:ℚ)+k*↑(s-b : ℕ) := by exact_mod_cast u
  have hv : 200*(n:ℚ) ≤ 200*(↑(s*r) : ℚ)+200*c+200*↑(T/2 : ℕ)+101*(k*↑(s-b : ℕ)) := by
    exact_mod_cast v
  dsimp only
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hv]⟩

end SunInitial
#print axioms SunInitial.inside
