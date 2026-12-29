import TailScalar
import Mathlib.Tactic.Ring

/-!
# Power bounds for a schedule covering a whole interval of lengths

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Throughout an interval, use the same radix, the same exterior test,
and one additional test for large caps in the nested region.
-/

namespace SunMid
open SunTail

set_option maxHeartbeats 650000

/-- Counts, precision bounds and exponents for one interval. -/
structure Band where
  L : ℕ
  g : ℕ
  s : ℕ
  R : ℕ
  N : ℕ
  e : ℕ
  w : ℕ
  hi : ℕ
  lo : ℕ

def Band.J (b : Band) := b.hi+b.lo
def Band.B (b : Band) := b.R+13*b.s-7
def M (k : ℕ) := (k-1).factorial
def need (k : ℕ) (b : Band) (i : ℕ) :=
  if i < b.s then M k / 2^(b.R-78) else M k / 2^(k-1)

def Low (k G : ℕ) : Prop :=
  ∃ U V : ℕ, U ≤ 2^78 ∧ V ≤ 2^59 ∧ Net k G 212497 U V
def High (k G : ℕ) (b : Band) : Prop :=
  ∃ U V : ℕ, U ≤ 2^b.w ∧ V ≤ 2^b.w ∧ Net k G (2^b.e) U V

structure Bounds (k : ℕ) (b : Band) : Prop where
  limit : k < 4096
  width : 0 < b.g
  outer : 0 < b.s
  trans : 4*k ≤ b.g*2048
  precise : 18 ≤ b.e
  big : b.e ≤ b.w
  exp : 78 ≤ b.w
  save : 78 ≤ b.R
  budget : M k < 2^b.N
  enough : k-1+b.w ≤ b.B
  fast : b.N ≤ b.B+(b.w+4+(b.e-1)*b.hi)
  slow : b.w+4 ≤ 65+16*b.lo

variable {k G X A f d u v : ℕ} {b : Band}

theorem diminish (h : f*2^d ≤ X) : (f*A/X)*2^d ≤ A := by
  by_cases e : f=0
  · simp [e]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  calc
    _ = f*A/X*(f*2^d) := by ring
    _ ≤ f*A/X*X := Nat.mul_le_mul_left _ h
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem hold (h : f*2^d ≤ X) (p : A*2^u ≤ M k) : (f*A/X)*2^(u+d) ≤ M k := by
  rw [pow_add,Nat.mul_comm (2^u),← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (diminish h)).trans p

theorem retain (h : f*2^d ≤ X) (p : A*2^u ≤ M k) : (f*A/X)*2^u ≤ M k := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_right u d))).trans (hold h p)

theorem shorten (h : f*2^d ≤ X) (p : A < 2^(u+d)) : f*A/X < 2^u := by
  rw [pow_add] at p
  exact Nat.lt_of_mul_lt_mul_right ((diminish h).trans_lt p)

theorem power_fit {U : ℕ} (h : A*2^(u+v) ≤ M k) (a : U ≤ 2^v) :
    A*U ≤ M k/2^u := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
  rw [Nat.add_comm,pow_add,← Nat.mul_assoc] at h
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A a)).trans h

theorem double_power (d : ℕ) (hd : 1 ≤ d) : 2*2^(d-1) = 2^d := by
  rw [← pow_succ',Nat.sub_add_cancel hd]

theorem final_cap (hk : k < 4096) (ha : A < 2^65) : 2*k*A+2 ≤ 2^78 := by
  have b := Nat.mul_le_mul_right A (show 2*k ≤ 8192 by omega)
  omega

theorem inner_step (h : Bounds k b) (i : ℕ) (hi : b.s ≤ i)
    (x : 65536 ≤ X) (xa : 2*X ≤ A) {V : ℕ} (v : 16*V ≤ A) :
    Step k b.s b.g i A X V 2 := by
  refine ⟨by omega,by decide,by simpa using xa,?_⟩
  rw [if_neg hi.not_gt]
  refine ⟨rfl,v,?_⟩
  have a := h.limit
  have c := h.width
  have gain := Nat.mul_le_mul_left X (show 1 ≤ b.g+2*(i-b.s) by omega)
  rw [Nat.mul_one] at gain
  omega

theorem outer_step (k : ℕ) (b : Band) (i : ℕ) (hi : i < b.s)
    (ha : 2^65 ≤ A) {V : ℕ} (v : V ≤ 2^59)
    (a : 2 ≤ f) (bnd : f ≤ 2048)
    (aim : if i+1 < b.s then 10 ≤ f else 4*k ≤ b.g*f) :
    Step k b.s b.g i A 212497 V f := by
  have c := Nat.mul_le_mul_right A (show 1 ≤ f-1 by omega)
  rw [Nat.one_mul] at c
  refine ⟨by decide,a,by omega,?_⟩
  rw [if_pos hi]
  exact ⟨by omega,by omega,aim⟩

#print axioms SunMid.hold
#print axioms SunMid.inner_step
end SunMid
