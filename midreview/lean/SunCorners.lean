import SunBalance

/-!
# From finitely many endpoint targets to rational guarantees

Two input masses, two moment slopes and two withheld moments produce
only eight endpoint witnesses per pair of actual sites.
-/

namespace SunAffine
set_option maxHeartbeats 1000000

structure Region where
  minMass : ℚ
  cap : ℕ
  low : ℚ
  high : ℚ

def Inside (f : Region) (R B : ℕ) : Prop :=
  f.minMass ≤ R ∧ R ≤ f.cap ∧ f.low*R ≤ B ∧ (B : ℚ) ≤ f.high*R

def Corners (f : Region) (m : Step) (H : ℚ) : Prop :=
  (∃ z w, Ideal m f.minMass (f.low*f.minMass) H z w) ∧
  (∃ z w, Ideal m f.cap (f.low*f.cap) H z w) ∧
  (∃ z w, Ideal m f.minMass (f.high*f.minMass) H z w) ∧
  (∃ z w, Ideal m f.cap (f.high*f.cap) H z w)

private theorem span {m : Step} {X Y t H p q a b : ℚ}
    (hx : X ≤ t) (hy : t ≤ Y)
    (A : ∃ z w, Ideal m (p*X+q) (a*X+b) H z w)
    (B : ∃ z w, Ideal m (p*Y+q) (a*Y+b) H z w) :
    ∃ z w, Ideal m (p*t+q) (a*t+b) H z w := by
  obtain ⟨z,w,hl⟩ := A
  obtain ⟨u,v,hu⟩ := B
  obtain ⟨r,s,hr,hs,h,he⟩ := mixWeights (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have dist : r*X+s*Y = t := by
    have e : (r+s)*t = t := by rw [h,one_mul]
    linarith only [e,he]
  refine ⟨_,_,within hr hs h hl.zfit hu.zfit,within hr hs h hl.wfit hu.wfit,?_,?_⟩
  · calc
      _ = r*(z+w)+s*(u+v) := by ring
      _ = p*(r*X+s*Y)+(r+s)*(q+2-m.ρ) := by rw [hl.mass,hu.mass]; ring
      _ = _ := by rw [dist,h]; ring
  · calc
      _ = r*(m.x.i*z + m.y.i*w)+s*(m.x.i*u + m.y.i*v) := by ring
      _ = a*(r*X+s*Y)+(r+s)*(b+m.x.i+m.y.i-H) := by rw [hl.moment,hu.moment]; ring
      _ = _ := by rw [dist,h]; ring

/-- Interpolate first in R and then in B. Degenerate intervals are allowed. -/
theorem targets {f : Region} {m : Step} {H : ℚ} {R B : ℕ}
    (c : Corners f m H) (s : Inside f R B) :
    ∃ z w, Ideal m R B H z w := by
  have line : ∀ t : ℚ, (∃ z w, Ideal m f.minMass (t*f.minMass) H z w) →
      (∃ z w, Ideal m f.cap (t*f.cap) H z w) → ∃ z w, Ideal m R (t*R) H z w := by
    intro t u v
    have hi : (R : ℚ) ≤ f.cap := by exact_mod_cast s.2.1
    simpa only [one_mul,add_zero] using
      span (m := m) (p := 1) (q := 0) (a := t) (b := 0) (H := H) s.1 hi
        (by simpa only [one_mul,add_zero] using u) (by simpa only [one_mul,add_zero] using v)
  obtain ⟨a,b,c,d⟩ := c
  simpa only [zero_mul,zero_add,one_mul,add_zero] using
    span (m := m) (p := 0) (q := R) (a := 1) (b := 0) (H := H) s.2.2.1 s.2.2.2
      (by simpa only [zero_mul,zero_add,one_mul,add_zero] using line f.low a b)
      (by simpa only [zero_mul,zero_add,one_mul,add_zero] using line f.high c d)

#print axioms SunAffine.targets
end SunAffine
