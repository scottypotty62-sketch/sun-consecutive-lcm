import SunGeometry

/-!
# Geometric factors in the endpoint and error checks

The same two comparisons control the total affine error at either site.
A nested pair has the wider incoming range, so its withholding factor
can use the entire inner strip divided by the minimum current width.
-/

namespace SunGeo
open SunSpacing SunAffine
set_option maxHeartbeats 1800000

def Limit (z : Pattern) (j : ℕ) (c : ℚ) : Prop :=
  if j < z.s then 1 ≤ c
  else 0 ≤ c ∧ ((z.k-1-2*z.s : ℕ) : ℚ) ≤ c*(z.g+2*(j-z.s) : ℕ)

theorem exterior {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head}
    (hx : Zone z j x) (rel : Directed z j x y) (outer : j < z.s)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.p : ℚ) ≤ (frame h y).low ∧ (frame h y).high ≤ x.q := by
  obtain ⟨l,_,u⟩ := frame_bounds (ordered hx rel) pos size
  rw [Directed,if_pos outer] at rel
  exact ⟨le_trans (by exact_mod_cast rel.2.1.le) l,u.trans (by exact_mod_cast rel.2.2.le)⟩

theorem retention {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {c : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (bound : Limit z j c)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.q : ℚ)-(frame h y).low ≤ c*w x ∧ (frame h y).high-x.p ≤ c*w x := by
  unfold Limit at bound
  split at bound
  next e =>
    obtain ⟨a,b⟩ := exterior hx rel e pos size
    have d : w x ≤ c*w x := le_mul_of_one_le_left (width_pos hx.1).le bound
    exact ⟨le_trans (sub_le_sub_left a _) d,le_trans (sub_le_sub_right b _) d⟩
  next e =>
    obtain ⟨l,_,u⟩ := frame_bounds (ordered hx rel) pos size
    rw [Directed,if_neg e] at rel
    unfold Zone at hx
    have width : ((z.g+2*(j-z.s) : ℕ) : ℚ) ≤ w x := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+2*(j-z.s)+x.p ≤ x.q)
    have R := bound.2.trans (mul_le_mul_of_nonneg_left width bound.1)
    constructor
    · refine le_trans (sub_le_sub_left l _) (le_trans ?_ R)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.k-1-2*z.s+y.p)
    · refine le_trans (sub_le_sub_right u _) (le_trans ?_ R)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.q ≤ z.k-1-2*z.s+x.p)

theorem separation {L U p d : ℚ} (ord : L ≤ U) (pos : 0 ≤ d)
    (l : L-p ≤ d) (u : p-U ≤ d) : max (L-p) 0 + max (p-U) 0 ≤ d := by
  rcases le_total p U with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),add_zero]
    exact max_le l pos
  · rw [max_eq_right (sub_nonpos.mpr (ord.trans e)),zero_add]
    exact max_le u pos

def distance (h : Head) (y : SunSpacing.Pair) (δ : ℚ) : ℚ :=
  δ*((frame h y).high-(frame h y).low)

theorem reach {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (push : Push z j (δ*(1-2*h.trim)-h.trim)) :
    (frame h y).low-x.p ≤ distance h y δ ∧ (x.q : ℚ)-(frame h y).high ≤ distance h y δ := by
  obtain ⟨a,b⟩ := shift hx rel push
  dsimp [distance,frame]
  unfold w at *
  constructor
  · linarith only [a]
  · linarith only [b]

theorem range {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (dd : 0 ≤ δ) (push : Push z j (δ*(1-2*h.trim)-h.trim))
    {i : ℕ} (li : x.p ≤ i) (ui : i ≤ x.q) :
    max ((frame h y).low-i) 0 + max ((i : ℚ)-(frame h y).high) 0 ≤ distance h y δ := by
  have ord := (frame_bounds (ordered hx rel) pos size).2.1
  obtain ⟨a,b⟩ := reach hx rel push
  exact separation ord (mul_nonneg dd (sub_nonneg.mpr ord))
    (le_trans (sub_le_sub_left (by exact_mod_cast li : (x.p : ℚ) ≤ i) _) a)
    (le_trans (sub_le_sub_right (by exact_mod_cast ui : (i : ℚ) ≤ x.q) _) b)

#print axioms retention
#print axioms range
end SunGeo
