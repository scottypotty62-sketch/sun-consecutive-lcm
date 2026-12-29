import SunCorners

/-! # One affine step with integral outgoing residuals -/

namespace SunAffine
set_option maxHeartbeats 1000000

structure Move where
  step : Step
  E : ℚ
  d : ℚ
  nextMin : ℚ
  nextCap : ℕ

def Move.dest (t : Move) : Region :=
  ⟨t.nextMin,t.nextCap,t.step.L,t.step.U⟩

/-- The upper cap can be any integer at least floor(ρ+E).
The minimum mass can be any rational at most ρ. -/
structure Legal (f : Region) (t : Move) : Prop where
  limits : Limits t.step f.cap t.E t.d
  low : Corners f t.step (t.step.L*t.step.ρ)
  high : Corners f t.step (t.step.U*t.step.ρ)
  nx : Net t.step t.step.x
  ny : Net t.step t.step.y
  positive : 0 ≤ t.step.ρ
  moment : 0 ≤ t.step.L
  under : t.nextMin ≤ t.step.ρ
  over : t.step.ρ+t.E < t.nextCap+1

private theorem residual {X Y : ℕ} {z : ℚ} (he : (X : ℚ)-Y=z) (hz : 0 ≤ z) :
    ∃ b : ℕ, X=Y+b ∧ (b : ℚ)=z := by
  have u : (Y : ℚ) ≤ X := by linarith only [he,hz]
  have v : Y ≤ X := by exact_mod_cast u
  refine ⟨X-Y,by omega,?_⟩
  rw [Nat.cast_sub v,he]

theorem advance {f : Region} {t : Move} {R B : ℕ}
    (h : Legal f t) (s : Inside f R B) :
    ∃ x y r b : ℕ, (0 < x ∧ x ∣ t.step.x.F) ∧ (0 < y ∧ y ∣ t.step.y.F) ∧
      R+2=x+y+r ∧ B+t.step.x.i+t.step.y.i=t.step.x.i*x+t.step.y.i*y+b ∧
      Inside t.dest r b := by
  have hR : (R : ℚ) ≤ f.cap := by exact_mod_cast s.2.1
  obtain ⟨x,y,dx,dy,lo,hi,lower,upper⟩ :=
    roundPair h.limits hR (targets h.low s) (targets h.high s) h.nx h.ny
  have pos := h.positive.trans lo
  have nr : ((R+2 : ℕ) : ℚ) - ((x+y : ℕ) : ℚ) = remMass R x y := by
    unfold remMass
    push_cast
    ring
  have nb : ((B+t.step.x.i+t.step.y.i : ℕ) : ℚ) -
      ((t.step.x.i*x+t.step.y.i*y : ℕ) : ℚ) = remMoment t.step B x y := by
    unfold remMoment
    push_cast
    ring
  obtain ⟨r,er,cr⟩ := residual nr pos
  obtain ⟨b,eb,cb⟩ := residual nb ((mul_nonneg h.moment pos).trans lower)
  rw [← cr] at lo hi lower upper
  rw [← cb] at lower upper
  refine ⟨x,y,r,b,dx,dy,er,eb,h.under.trans lo,?_,lower,upper⟩
  have ceiling : r < t.nextCap+1 := by exact_mod_cast hi.trans_lt h.over
  exact Nat.le_of_lt_succ ceiling

#print axioms SunAffine.advance
end SunAffine
