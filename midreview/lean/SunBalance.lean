import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational interpolation for asymmetric affine rounding bounds

Choose only the two endpoint solutions of the linear mass and moment
equations. Interpolate those solutions with nonnegative rational weights.
This avoids a continuity argument for either ideal targets or rounded values.
-/

namespace SunAffine
set_option maxHeartbeats 1000000

structure Site where
  i : ℕ
  F : ℕ
  lo : ℚ
  hi : ℚ

structure Step where
  x : Site
  y : Site
  L : ℚ
  U : ℚ
  ρ : ℚ
  a : ℚ
  b : ℚ

def InRange (s : Site) (z : ℚ) : Prop := s.lo ≤ z ∧ z ≤ s.hi

def left (m : Step) (s : Site) : ℚ := max (m.L - s.i) 0

def right (m : Step) (s : Site) : ℚ := max ((s.i : ℚ) - m.U) 0

def shortfall (m : Step) (z : ℚ) : ℚ := m.a*z + m.b

def lowCost (m : Step) (z w : ℚ) : ℚ :=
  left m m.x * shortfall m z + left m m.y * shortfall m w

def highCost (m : Step) (z w : ℚ) : ℚ :=
  right m m.x * shortfall m z + right m m.y * shortfall m w

/-- H is the withheld moment. At the endpoints it equals Lρ or Uρ. -/
structure Ideal (m : Step) (R B H z w : ℚ) : Prop where
  zfit : InRange m.x z
  wfit : InRange m.y w
  mass : z+w = R+2-m.ρ
  moment : m.x.i*z + m.y.i*w = B+m.x.i+m.y.i-H

theorem mixWeights {l u : ℚ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    ∃ r s : ℚ, 0 ≤ r ∧ 0 ≤ s ∧ r+s=1 ∧ r*l=s*u := by
  by_cases h : l+u = 0
  · exact ⟨1,0,by decide,le_rfl,by ring,by linarith only [hl,hu,h]⟩
  have d : 0 < l+u := lt_of_le_of_ne (add_nonneg hl hu) (Ne.symm h)
  refine ⟨u/(l+u),l/(l+u),div_nonneg hu d.le,div_nonneg hl d.le,?_,?_⟩
  · rw [← add_div, add_comm u, div_self h]
  · field_simp

theorem within {r s z w : ℚ} {i : Site} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r+s = 1) (hz : InRange i z) (hw : InRange i w) :
    InRange i (r*z+s*w) := by
  constructor
  · have t := congrArg (fun c => c*i.lo) h
    linarith only [t,mul_le_mul_of_nonneg_left hz.1 hr,mul_le_mul_of_nonneg_left hw.1 hs]
  · have t := congrArg (fun c => c*i.hi) h
    linarith only [t,mul_le_mul_of_nonneg_left hz.2 hr,mul_le_mul_of_nonneg_left hw.2 hs]

private theorem blend {R B H J z w u v r s : ℚ} {m : Step}
    (hl : Ideal m R B H z w) (hu : Ideal m R B J u v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s=1) :
    Ideal m R B (r*H+s*J) (r*z+s*u) (r*w+s*v) := by
  refine ⟨within hr hs h hl.zfit hu.zfit,within hr hs h hl.wfit hu.wfit,?_,?_⟩
  · calc
      _ = r*(z+w)+s*(u+v) := by ring
      _ = (r+s)*(R+2-m.ρ) := by rw [hl.mass,hu.mass]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = r*(m.x.i*z + m.y.i*w)+s*(m.x.i*u + m.y.i*v) := by ring
      _ = (r+s)*(B+m.x.i+m.y.i)-(r*H+s*J) := by rw [hl.moment,hu.moment]; ring
      _ = _ := by rw [h,one_mul]

private theorem mixCost (m : Step) {r s : ℚ} (z w u v : ℚ) (h : r+s=1) :
    lowCost m (r*z+s*u) (r*w+s*v) =
      r*lowCost m z w + s*lowCost m u v := by
  have e : ∀ z u, shortfall m (r*z+s*u) = r*shortfall m z+s*shortfall m u := by
    intro z u
    unfold shortfall
    calc
      _ = m.a*(r*z+s*u)+(r+s)*m.b := by rw [h,one_mul]
      _ = _ := by ring
  unfold lowCost
  rw [e z u,e w v]
  ring

/-- Convex interpolation produces a withheld moment that protects
both endpoints against all independent errors within their allowances. -/
theorem balance {R B : ℚ} {m : Step}
    (low : ∃ z w, Ideal m R B (m.L*m.ρ) z w)
    (high : ∃ z w, Ideal m R B (m.U*m.ρ) z w)
    (guard : ∀ H z w, Ideal m R B H z w →
      0 ≤ lowCost m z w ∧ 0 ≤ highCost m z w ∧
      lowCost m z w + highCost m z w ≤ (m.U-m.L)*m.ρ) :
    ∃ H z w, Ideal m R B H z w ∧
      lowCost m z w ≤ H-m.L*m.ρ ∧ highCost m z w ≤ m.U*m.ρ-H := by
  obtain ⟨z,w,hl⟩ := low
  obtain ⟨u,v,hu⟩ := high
  obtain ⟨l,_,_⟩ := guard _ _ _ hl
  obtain ⟨_,e,f⟩ := guard _ _ _ hu
  obtain ⟨r,s,hr,hs,h,hcost⟩ := mixWeights l
    (show 0 ≤ (m.U-m.L)*m.ρ-lowCost m u v by linarith only [e,f])
  have sol := blend hl hu hr hs h
  have eqn : lowCost m (r*z+s*u) (r*w+s*v) = r*(m.L*m.ρ)+s*(m.U*m.ρ)-m.L*m.ρ := by
    rw [mixCost m z w u v h]
    have one : (r+s)*(m.L*m.ρ) = m.L*m.ρ := by rw [h,one_mul]
    linarith only [hcost,one]
  obtain ⟨_,_,hgu⟩ := guard _ _ _ sol
  exact ⟨_,_,_,sol,eqn.le,by linarith only [eqn,hgu]⟩


/-- A single set of affine and geometric bounds, independent of the
incoming mass, moment and chosen interpolation weight. -/
structure Limits (m : Step) (A E d : ℚ) : Prop where
  lx : 0 ≤ m.x.lo
  ly : 0 ≤ m.y.lo
  slope : 0 ≤ m.a
  intercept : 0 ≤ m.b
  dist : 0 ≤ d
  dx : left m m.x + right m m.x ≤ d
  dy : left m m.y + right m m.y ≤ d
  err : m.a*(A+2-m.ρ)+2*m.b ≤ E
  fits : d*E ≤ (m.U-m.L)*m.ρ

private theorem shortBound {R B H z w A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A) (h : Ideal m R B H z w) :
    shortfall m z + shortfall m w ≤ E := by
  have r := mul_le_mul_of_nonneg_left hR lim.slope
  have eqn : m.a*(z+w) = m.a*(R+2-m.ρ) := by rw [h.mass]
  unfold shortfall
  linarith only [r,lim.err,eqn]

theorem budget {R B A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A) :
    ∀ H z w, Ideal m R B H z w →
      0 ≤ lowCost m z w ∧ 0 ≤ highCost m z w ∧
      lowCost m z w + highCost m z w ≤ (m.U-m.L)*m.ρ := by
  intro H z w h
  have hz : 0 ≤ shortfall m z :=
    add_nonneg (mul_nonneg lim.slope (lim.lx.trans h.zfit.1)) lim.intercept
  have hw : 0 ≤ shortfall m w :=
    add_nonneg (mul_nonneg lim.slope (lim.ly.trans h.wfit.1)) lim.intercept
  have x := mul_le_mul_of_nonneg_right lim.dx hz
  have y := mul_le_mul_of_nonneg_right lim.dy hw
  have sum := mul_le_mul_of_nonneg_left (shortBound lim hR h) lim.dist
  unfold lowCost highCost
  refine ⟨?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg (le_max_right _ _) hz) (mul_nonneg (le_max_right _ _) hw)
  · exact add_nonneg (mul_nonneg (le_max_right _ _) hz) (mul_nonneg (le_max_right _ _) hw)
  · linarith only [x,y,sum,lim.fits]

/-- Downward approximation on one rational interval. -/
def Net (m : Step) (s : Site) : Prop :=
  ∀ z, InRange s z → ∃ x : ℕ, 0 < x ∧ x ∣ s.F ∧ (x : ℚ) ≤ z ∧ z-x ≤ shortfall m z

private theorem charge {e t c : ℚ} (he : 0 ≤ e) (ht : e ≤ t) :
    c*e ≤ max c 0*t :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) he).trans
    (mul_le_mul_of_nonneg_left ht (le_max_right _ _))

def remMass (R : ℚ) (x y : ℕ) : ℚ := R+2-x-y

def remMoment (m : Step) (B : ℚ) (x y : ℕ) : ℚ :=
  B+m.x.i+m.y.i-m.x.i*(x : ℚ)-m.y.i*(y : ℚ)

/-- Two endpoint witnesses and two interval nets suffice for a
simultaneous rounding with guaranteed residual location. -/
theorem roundPair {R B A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A)
    (low : ∃ z w, Ideal m R B (m.L*m.ρ) z w)
    (high : ∃ z w, Ideal m R B (m.U*m.ρ) z w)
    (nx : Net m m.x) (ny : Net m m.y) :
    ∃ x y : ℕ, (0 < x ∧ x ∣ m.x.F) ∧ (0 < y ∧ y ∣ m.y.F) ∧
      m.ρ ≤ remMass R x y ∧ remMass R x y ≤ m.ρ+E ∧
      m.L * remMass R x y ≤ remMoment m B x y ∧
      remMoment m B x y ≤ m.U * remMass R x y := by
  obtain ⟨H,z,w,sol,lowOK,highOK⟩ := balance low high (budget lim hR)
  obtain ⟨x,px,dx,ex,tx⟩ := nx _ sol.zfit
  obtain ⟨y,py,dy,ey,ty⟩ := ny _ sol.wfit
  have fm : remMass R x y = m.ρ+(z-x)+(w-y) := by
    unfold remMass
    linarith only [sol.mass]
  have fz : remMoment m B x y = H+m.x.i*(z-x)+m.y.i*(w-y) := by
    unfold remMoment
    linarith only [sol.moment]
  refine ⟨x,y,⟨px,dx⟩,⟨py,dy⟩,?_,?_,?_,?_⟩
  · linarith only [fm,ex,ey]
  · linarith only [fm,tx,ty,shortBound lim hR sol]
  · rw [fm,fz]
    have xcost := charge (c := m.L-m.x.i) (sub_nonneg.mpr ex) tx
    have ycost := charge (c := m.L-m.y.i) (sub_nonneg.mpr ey) ty
    unfold lowCost left at lowOK
    linarith only [xcost,ycost,lowOK]
  · rw [fm,fz]
    have xcost := charge (c := (m.x.i : ℚ)-m.U) (sub_nonneg.mpr ex) tx
    have ycost := charge (c := (m.y.i : ℚ)-m.U) (sub_nonneg.mpr ey) ty
    unfold highCost right at highOK
    linarith only [xcost,ycost,highOK]

#print axioms SunAffine.balance
#print axioms SunAffine.budget
#print axioms SunAffine.roundPair
end SunAffine
