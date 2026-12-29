import LongGeometry
import TailScalar

/-!
# Lower bounds for the two shares

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
These are rational inequalities. They are separated from the discrete
choice of positions and from the choice of divisor nets.
-/

namespace SunTail
set_option maxHeartbeats 800000

def rho (X f A : ℕ) : ℚ := ((f:ℚ)-1)*A/X

theorem rho_bounds {A X f : ℕ} (xp : 0 < X) (fp : 2 ≤ f) (r : 2*X ≤ (f-1)*A) :
    2 ≤ rho X f A ∧ (X:ℚ) * rho X f A = ((f:ℚ)-1)*A := by
  have x : 0 < (X:ℚ) := by exact_mod_cast xp
  have e : (X:ℚ) * rho X f A = ((f:ℚ)-1)*A := by
    unfold rho
    field_simp
  refine ⟨?_,e⟩
  apply (mul_le_mul_iff_right₀ x).mp
  rw [e,mul_comm (X:ℚ)]
  have cast : ((f-1:ℕ):ℚ) = (f:ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ f), Nat.cast_one]
  rw [← cast]
  exact_mod_cast r

theorem outer_reserve {A X f : ℕ} (xp : 0 < X) (fp : 2 ≤ f)
    (r : 2*X ≤ (f-1)*A) (xs : 60*(f-1) ≤ X) :
    60*rho X f A ≤ (A:ℚ) := by
  obtain ⟨_,e⟩ := rho_bounds xp fp r
  have x : 0 < (X:ℚ) := by exact_mod_cast xp
  have t : (60:ℚ)*((f:ℚ)-1) ≤ X := by
    rw [← Nat.cast_one (R:=ℚ),← Nat.cast_sub (by omega : 1 ≤ f)]
    exact_mod_cast xs
  apply (mul_le_mul_iff_right₀ x).mp
  rw [mul_left_comm,e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)

theorem one_side {A V R d H x y : ℚ} (a : 0 ≤ A) (v : 0 ≤ V) (r : 0 ≤ R)
    (h : 0 ≤ H) (hi : d ≤ H) (gap : 6*H ≤ 61*x) (reach : y ≤ H)
    (need : 32*V ≤ A) (safe : 60*R ≤ A) :
    d*V ≤ x*(A/2) - y*R := by
  have aa := mul_le_mul_of_nonneg_right hi v
  have bb := mul_le_mul_of_nonneg_right gap a
  have cc := mul_le_mul_of_nonneg_right reach r
  have dd := mul_le_mul_of_nonneg_left need h
  have ee := mul_le_mul_of_nonneg_left safe h
  linarith only [aa,bb,cc,dd,ee,mul_nonneg h a]

theorem outer_shares {A V R k p q c : ℚ} (a : 0 ≤ A) (v : 0 ≤ V) (r : 0 ≤ R)
    (p0 : 0 ≤ p) (pk : 100*p ≤ 39*k) (qk : 61*k ≤ 100*q) (bound : q ≤ k)
    (c0 : 0 ≤ c) (ck : c ≤ k) (need : 32*V ≤ A) (safe : 60*R ≤ A) :
    (q-p)*V ≤ (k/2-k/20-p)*(A/2) - (c-p)*R ∧
    (q-p)*V ≤ (q-k/2-k/20)*(A/2) - (q-c)*R := by
  constructor
  · apply one_side (H:=k-p) a v r _ _ _ _ need safe
    · linarith only [p0,pk]
    · linarith only [bound]
    · linarith only [pk]
    · linarith only [ck]
  · apply one_side (H:=q) a v r _ _ _ _ need safe
    · linarith only [p0,pk,qk]
    · linarith only [p0]
    · linarith only [qk]
    · linarith only [c0]

theorem inner_shares {A V R k p q c X : ℚ}
    (res : X*R = (2-1)*A) (v : 16*V ≤ A) (safe : 16*k ≤ X*(q-p))
    (r : 0 ≤ R) (p0 : 0 ≤ p) (pq : p ≤ q) (qk : q ≤ k)
    (c0 : 0 ≤ c) (ck : c ≤ k) :
    (q-p)*V ≤ ((p+q)/2-(q-p)/4-p)*(A/2) - (c-p)*R ∧
    (q-p)*V ≤ (q-(p+q)/2-(q-p)/4)*(A/2) - (q-c)*R := by
  have e := mul_le_mul_of_nonneg_right safe r
  rw [show X*(q-p)*R = (q-p)*(X*R) by ring,res] at e
  have t := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr pq)
  have l := mul_le_mul_of_nonneg_right (show c-p ≤ k by linarith only [ck,p0]) r
  have u := mul_le_mul_of_nonneg_right (show q-c ≤ k by linarith only [qk,c0]) r
  constructor
  · linarith only [e,t,l]
  · linarith only [e,t,u]

#print axioms SunTail.outer_shares
#print axioms SunTail.inner_shares
end SunTail
