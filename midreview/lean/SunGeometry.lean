import SunRouting
import SunEnvelope

/-!
# Geometry of the moving intervals

A step sees a current pair and a destination pair. The first interval
is drawn across the whole block. Later intervals are trimmed fractions
of the current pair. At the last nested step the destination may reuse
the same pair as an interval reference, without reusing any coefficients.
-/

namespace SunGeo
open SunSpacing SunAffine
set_option maxHeartbeats 1700000

structure Head where
  cap : ℕ
  minimum : ℚ
  trim : ℚ

def w (x : SunSpacing.Pair) : ℚ := (x.q : ℚ)-x.p

def frame (h : Head) (x : SunSpacing.Pair) : Region :=
  ⟨h.minimum,h.cap,(x.p : ℚ)+h.trim*w x,(x.q : ℚ)-h.trim*w x⟩

def incoming (z : Pattern) (j : ℕ) (h : Head) (x : SunSpacing.Pair) : Region :=
  frame h (if j=0 then ⟨0,z.k-1⟩ else x)

def Directed (z : Pattern) (j : ℕ) (x y : SunSpacing.Pair) : Prop :=
  if j < z.s then Zone z (j+1) y ∧ x.p < y.p ∧ y.q < x.q
  else z.s ≤ y.p ∧ y.p ≤ x.p ∧ x.q ≤ y.q ∧ y.q+z.s < z.k

theorem follow {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair}
    (hy : Zone z (j+1) y) (link : Links z j x y) : Directed z j x y := by
  unfold Directed
  unfold Links at link
  split
  next e => exact ⟨hy,(if_pos e).mp link⟩
  next e =>
    rw [if_neg e] at link
    unfold Zone at hy
    omega

theorem endStep {z : Pattern} {j : ℕ} {x : SunSpacing.Pair}
    (hx : Zone z j x) (hj : z.s ≤ j) : Directed z j x x := by
  rw [Directed,if_neg (not_lt.mpr hj)]
  unfold Zone at hx
  omega

theorem width_pos {x : SunSpacing.Pair} (h : x.p < x.q) : 0 < w x :=
  sub_pos.mpr (by exact_mod_cast h)

theorem frame_bounds {x : SunSpacing.Pair} {h : Head} (ord : x.p < x.q)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.p : ℚ) ≤ (frame h x).low ∧ (frame h x).low ≤ (frame h x).high ∧
      (frame h x).high ≤ x.q := by
  have m := mul_nonneg pos (width_pos ord).le
  have n := mul_le_mul_of_nonneg_right size (width_pos ord).le
  dsimp [frame]
  refine ⟨le_add_of_nonneg_right m,?_,sub_le_self _ m⟩
  unfold w at n ⊢
  linarith only [n]

def Accept (z : Pattern) (j : ℕ) (Q t : ℚ) : Prop :=
  if j=0 then
    t*(((z.k-1 : ℕ) : ℚ)-z.P) ≤ Q*(z.k-1 : ℕ)-z.P
  else t ≤ Q

theorem shares {z : Pattern} {j : ℕ} {x : SunSpacing.Pair} {h : Head} {t : ℚ}
    (hs : 1 ≤ z.s) (hx : Zone z j x) (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (ht : 0 ≤ t) (small : t ≤ 1) (ok : Accept z j h.trim t) :
    (incoming z j h x).low ≤ (incoming z j h x).high ∧
      t*w x ≤ (incoming z j h x).low-x.p ∧
      t*w x ≤ (x.q : ℚ)-(incoming z j h x).high := by
  unfold incoming
  unfold Accept at ok
  by_cases first : j=0
  · subst j
    rw [if_pos rfl] at ok ⊢
    have ord : 0 < z.k-1 := by unfold Zone at hx; omega
    refine ⟨(frame_bounds (x := ⟨0,z.k-1⟩) ord pos size).2.1,?_,?_⟩
    · have b : (x.q : ℚ) ≤ (z.k-1 : ℕ) := by
        exact_mod_cast (by unfold Zone at hx; omega : x.q ≤ z.k-1)
      have a : (x.p : ℚ) ≤ z.P := by
        exact_mod_cast (by unfold Zone at hx; omega : x.p ≤ z.P)
      have e := mul_le_mul_of_nonneg_left b ht
      have f := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr a)
      simp only [w,frame,Nat.cast_zero,sub_zero,zero_add]
      linarith only [ok,e,f]
    · have a : ((z.k-1 : ℕ) : ℚ) ≤ x.q+(z.P : ℚ) := by
        exact_mod_cast (by unfold Zone at hx; omega : z.k-1 ≤ x.q+z.P)
      have e := mul_nonneg ht (Nat.cast_nonneg (α := ℚ) x.p)
      have f := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr a)
      simp only [w,frame,Nat.cast_zero,sub_zero,zero_add]
      linarith only [ok,e,f]
  · rw [if_neg first] at ok ⊢
    have e := mul_le_mul_of_nonneg_right ok (width_pos hx.1).le
    refine ⟨(frame_bounds hx.1 pos size).2.1,?_,?_⟩ <;> dsimp [frame] <;> linarith only [e]

def Push (z : Pattern) (j : ℕ) (r : ℚ) : Prop :=
  0 ≤ r ∧ (j < z.s →
    if j+1 < z.s then
      (z.P : ℚ)+1 ≤ r*(z.k-1-2*(j+1)-z.P : ℕ)
    else ((z.k-1-2*j : ℕ) : ℚ)-z.g ≤ r*z.g)

theorem moves {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (ny : Zone z (j+1) y)
    (ext : j < z.s) (push : Push z j r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  have move := push.2 ext
  unfold Zone at hx ny
  split at move
  · have span : ((z.k-1-2*(j+1)-z.P : ℕ) : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.k-1-2*(j+1)-z.P+y.p ≤ y.q)
    have m := move.trans (mul_le_mul_of_nonneg_left span push.1)
    constructor
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.p ≤ z.P+1+x.p)
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.P+1+y.q)
  · have span : (z.g : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+y.p ≤ y.q)
    have m := move.trans (mul_le_mul_of_nonneg_left span push.1)
    constructor
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : y.p+z.g ≤ z.k-1-2*j+x.p)
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : x.q+z.g ≤ z.k-1-2*j+y.q)

theorem ordered {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair}
    (hx : Zone z j x) (rel : Directed z j x y) : y.p < y.q := by
  unfold Directed at rel
  split at rel
  · exact rel.1.1
  · have := hx.1;omega

theorem shift {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (push : Push z j r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  have pos := mul_nonneg push.1 (width_pos (ordered hx rel)).le
  unfold Directed at rel
  split at rel
  next e => exact moves hx rel.1 e push
  · exact ⟨le_trans (sub_nonpos.mpr (by exact_mod_cast rel.2.1)) pos,
      le_trans (sub_nonpos.mpr (by exact_mod_cast rel.2.2.1)) pos⟩

#print axioms shares
#print axioms shift
end SunGeo
