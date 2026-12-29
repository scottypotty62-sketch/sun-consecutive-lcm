import SunProfileJoin
import SunBalance

/-!
# Soundness of stacked dyadic certificates

The checker accepts a sector only if every target at every requested
exponent rounds down to a divisor with the relative error guarantee.
A split can subdivide the exponent range or insert one angular point
that represents a suitable divisor at all the current exponents.
-/

namespace SunProfile
set_option maxHeartbeats 1200000

def Denominators (p : Grid) : Prop :=
  ∀ j : ℕ, p.bottom ≤ j → j ≤ p.top → ∀ z : ℚ,
    2^j ≤ z → z ≤ 2^(j+1) →
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧
      (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d

private def Hit (p : Grid) (j : ℕ) (z : ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ ((d * 2^(p.H-j) : ℕ) : ℚ) ≤ z ∧
   (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*((d * 2^(p.H-j) : ℕ) : ℚ)

private def Segment (p : Grid) (L U a b x y : ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b → ∀ z : ℚ, (L : ℚ) ≤ z → z ≤ U →
    ((ratio p j : ℚ)+1)*x < (ratio p j : ℚ)*z →
    (y=0 ∨ z < y) → Hit p j z

private theorem bounded {p : Grid} {a j n : ℕ} (lo : a ≤ j) (hi : j ≤ a+n) :
    ratio p j ≤ worst p a n := by
  induction n with
  | zero =>
    have eq : j=a := by omega
    rw [eq,worst]
  | succ n ih =>
    rw [worst]
    by_cases q : j ≤ a+n
    · exact le_max_of_le_left (ih q)
    · have eq : j=a+n+1 := by omega
      rw [eq]
      exact le_max_right _ _

private theorem shorten {r R x y : ℕ} (le : r ≤ R) (ok : R*y ≤ (R+1)*x) :
    (r : ℚ)*y ≤ ((r : ℚ)+1)*x := by
  suffices r*y ≤ (r+1)*x by exact_mod_cast this
  have h := Nat.mul_le_mul_right (y-x) le
  rw [Nat.mul_sub,Nat.mul_sub] at h
  rw [Nat.add_mul,Nat.one_mul] at ok ⊢
  omega

private theorem closed {p : Grid} {L U a b x y : ℕ}
    (h : gap x y L U (worst p a (b-a)) = true) :
    Segment p L U a b x y := by
  intro j lo hi z hz hu left right
  have le : ratio p j ≤ worst p a (b-a) := bounded lo (by omega)
  have pos : (0 : ℚ) ≤ ratio p j := Nat.cast_nonneg _
  unfold gap at h
  split at h
  · have g := shorten le (of_decide_eq_true h)
    exact False.elim (left.not_ge ((mul_le_mul_of_nonneg_left hu pos).trans g))
  · rcases right with e | t
    · contradiction
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · have e : (y : ℚ) ≤ L := by exact_mod_cast h
      exact False.elim (t.not_ge (e.trans hz))
    · exact False.elim (left.not_ge ((mul_le_mul_of_nonneg_left t.le pos).trans (shorten le h)))

private theorem insert {p : Grid} {L U a b x y d : ℕ}
    (hb : b ≤ p.H) (hd : 0 < d) (dv : p.F%(d <<< (b-a)) = 0)
    (l : Segment p L U a b x (d <<< (p.H-a)))
    (r : Segment p L U a b (d <<< (p.H-a)) y) : Segment p L U a b x y := by
  intro j lo hi z hz hu left right
  by_cases above : (↑(d <<< (p.H-a)) : ℚ) ≤ z
  · by_cases near : (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*↑(d <<< (p.H-a))
    · rw [Nat.shiftLeft_eq] at dv above near
      have div : d * 2^(j-a) ∣ p.F :=
        dvd_trans (Nat.mul_dvd_mul_left d (pow_dvd_pow 2 (by omega : j-a ≤ b-a)))
          (Nat.dvd_of_mod_eq_zero dv)
      refine ⟨d * 2^(j-a),by positivity,div,?_⟩
      rw [Nat.mul_assoc,← pow_add,show j-a+(p.H-j) = p.H-a by omega]
      exact ⟨above,near⟩
    · exact r j lo hi z hz hu (lt_of_not_ge near) right
  · exact l j lo hi z hz hu left (.inr (lt_of_not_ge above))

private theorem sound {p : Grid} {L U n a b x y c : ℕ} (hb : b ≤ p.H)
    (h : check p L U n a b x y c = true) : Segment p L U a b x y := by
  induction n generalizing a b x y c with
  | zero =>
    rw [check] at h
    exact closed h
  | succ n ih =>
    rw [check] at h
    split at h
    · exact closed h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ab,l⟩,r⟩ := h
      intro j lo hi
      by_cases m : j ≤ (a+b)/2
      · exact ih (by omega) l j lo m
      · exact ih hb r j (by omega) hi
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨pos,dv⟩,l⟩,r⟩ := h
      exact insert hb pos dv (ih hb l) (ih hb r)

private theorem span {p : Grid} {a m : ℕ} (hm : 0 < m) (ht : p.top ≤ p.H)
    (tiles : Tiles p a (a+m)) : Segment p (a*unit p) ((a+m)*unit p) p.bottom p.top 0 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨c,h⟩ := tiles (a+m) (by omega) (by omega)
    have t := sound ht (show check p ((a+m)*unit p) ((a+m+1)*unit p) 48 p.bottom p.top 0 0 c = true from by exact h)
    intro j lo hi z hz hu left right
    by_cases e : (↑((a+m)*unit p) : ℚ) ≤ z
    · exact t j lo hi z e hu left right
    · have pos : 0 < m := by
        by_contra he
        have eq : m=0 := by omega
        rw [eq,Nat.add_zero] at e
        contradiction
      have sub : Tiles p a (a+m) := fun i h1 h2 => tiles i h1 (by omega)
      exact ih pos sub j lo hi z hz (le_of_not_ge e) left right

theorem ofTiles {p : Grid} (ht : p.top ≤ p.H) (hw : p.width ≤ p.H)
    (tiles : Tiles p (2^p.width) (2^p.width+2^p.width)) : Denominators p := by
  intro j lo hi z hz hu
  have bot : 2^p.width * unit p = 2^p.H := by
    unfold unit
    rw [Nat.shiftLeft_eq,one_mul,← pow_add,show p.width + (p.H-p.width) = p.H by omega]
  have top : (2^p.width+2^p.width) * unit p = 2^(p.H+1) := by
    rw [Nat.add_mul,bot,pow_succ,Nat.mul_two]
  have step := span (by positivity : 0 < 2^p.width) ht tiles
  rw [bot,top] at step
  have l := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℚ) ≤ 2^(p.H-j))
  have h := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℚ) ≤ 2^(p.H-j))
  rw [← pow_add,show j+(p.H-j) = p.H by omega] at l
  rw [← pow_add (2 : ℚ) (j+1) (p.H-j),show j+1+(p.H-j) = p.H+1 by omega] at h
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have rpos : (0 : ℚ) < ratio p j := by unfold ratio; positivity
  obtain ⟨d,hd,dv,a,b⟩ := step j lo hi (z*2^(p.H-j)) (by exact_mod_cast l)
    (by exact_mod_cast h) (by rw [Nat.cast_zero,mul_zero]; positivity) (.inl rfl)
  push_cast at a b
  rw [← mul_assoc,← mul_assoc] at b
  exact ⟨d,hd,dv,le_of_mul_le_mul_right a (by positivity),le_of_mul_le_mul_right b (by positivity)⟩

#print axioms ofTiles
end SunProfile
