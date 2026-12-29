import SunCentered
import SunCorners

/-!
# Recovering the initial integral residual

For a changed slope, W is the scale used for the new block and e is
the integer error numerator. For ordinary rounding, W=e=1.
The error inequalities compare twice the centered moment.
-/

namespace SunMiddle
open SunAffine
set_option maxHeartbeats 1200000

def Close (K n r S W e : ℕ) : Prop :=
  W*(2*r+K)*S ≤ 2*W*n+e*S ∧ 2*W*n ≤ W*(2*r+K)*S+e*S

theorem closeOfNearest {r K S n : ℕ} (hr : 0 < r)
    (lo : (2*r+K-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+K+1)*S) :
    Close K n r S 1 1 := by
  have e : (2*r+K-1)+1 = 2*r+K := by omega
  have h := congrArg (fun y => y*S) e
  constructor <;> linarith only [lo,hi,h]

/-- The start conditions are independent of the target and of the
positions where the prime maxima occurred. -/
structure Start (a : Region) (K S C Z W e : ℕ) : Prop where
  pos : 0 < W
  mass : C ≤ S
  lower : a.minMass ≤ (S : ℚ)-C
  upper : S ≤ a.cap
  low : 0 ≤ a.low
  left : 2*a.low ≤ K
  right : (K : ℚ) ≤ 2*a.high
  smallL : ((e*S+W*Z : ℕ) : ℚ) ≤ (W : ℚ)*(K-2*a.low)*((S : ℚ)-C)
  smallU : ((e*S+W*Z : ℕ) : ℚ) ≤ (W : ℚ)*(2*a.high-K)*((S : ℚ)-C)

private theorem middle {K n r S C Z W e M J R : ℕ} {a : Region}
    (start : Start a K S C Z W e) (near : Close K n r S W e)
    (paid : M ≤ C) (bound₁ : 2*J ≤ K*M+Z) (bound₂ : K*M ≤ 2*J+Z)
    (sum : M+R=S) :
    a.low*R ≤ (n : ℚ)-S*r-J ∧ (n : ℚ)-S*r-J ≤ a.high*R := by
  have rel : (S : ℚ)-C ≤ R := by
    have q : S ≤ C+R := by omega
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast q
  have pos : 0 < (W : ℚ) := by exact_mod_cast start.pos
  have d : 0 < (2 : ℚ)*W := mul_pos (by decide) pos
  have cash : (W : ℚ)*K*(M+(R : ℚ)) = (W : ℚ)*K*S := by
    exact_mod_cast congrArg (fun t => W*K*t) sum
  obtain ⟨nl,nu⟩ := near
  have j₁ := Nat.mul_le_mul_left W bound₁
  have j₂ := Nat.mul_le_mul_left W bound₂
  have nl' : (W : ℚ)*(2*r+K)*S ≤ 2*(W : ℚ)*n+e*S := by exact_mod_cast nl
  have nu' : 2*(W : ℚ)*n ≤ (W : ℚ)*(2*r+K)*S+e*S := by exact_mod_cast nu
  have b₁ : (W : ℚ)*(2*J) ≤ (W : ℚ)*(K*M+Z) := by exact_mod_cast j₁
  have b₂ : (W : ℚ)*(K*M) ≤ (W : ℚ)*(2*J+Z) := by exact_mod_cast j₂
  constructor
  · have h := start.smallL.trans
      (mul_le_mul_of_nonneg_left rel (mul_nonneg pos.le (sub_nonneg.mpr start.left)))
    push_cast at h
    apply le_of_mul_le_mul_left _ d
    linarith only [h,nl',b₁,cash]
  · have h := start.smallU.trans
      (mul_le_mul_of_nonneg_left rel (mul_nonneg pos.le (sub_nonneg.mpr start.right)))
    push_cast at h
    apply le_of_mul_le_mul_left _ d
    linarith only [h,nu',b₂,cash]

theorem initialResidual {K n r S C Z W e M J : ℕ} {a : Region}
    (start : Start a K S C Z W e) (near : Close K n r S W e)
    (paid : M ≤ C) (bound₁ : 2*J ≤ K*M+Z) (bound₂ : K*M ≤ 2*J+Z) :
    ∃ R B : ℕ, Inside a R B ∧ M+R=S ∧ S*r+(J+B)=n := by
  let R := S-M
  have total : M+R = S := Nat.add_sub_of_le (paid.trans start.mass)
  obtain ⟨lo,hi⟩ := middle start near paid bound₁ bound₂ total
  have residual : S*r+J ≤ n := by
    have h := (mul_nonneg start.low (Nat.cast_nonneg R)).trans lo
    have e : (S : ℚ)*r+J ≤ n := by linarith only [h]
    exact_mod_cast e
  let B := n-(S*r+J)
  have exactB : (n : ℚ)-S*r-J = B := by
    unfold B
    rw [Nat.cast_sub residual,Nat.cast_add,Nat.cast_mul]
    ring
  rw [exactB] at lo hi
  have hR : (S : ℚ)-C ≤ R := by
    have h : S ≤ R+C := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  refine ⟨R,B,⟨start.lower.trans hR,?_,lo,hi⟩,total,?_⟩
  · exact (Nat.sub_le S M).trans start.upper
  · unfold B
    omega

#print axioms SunMiddle.closeOfNearest
#print axioms SunMiddle.initialResidual
end SunMiddle
