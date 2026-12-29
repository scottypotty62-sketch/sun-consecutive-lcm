import DivisorNets
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Scalar certificates for the two-region schedule

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Each token certifies the entire range of allowed input caps for each
site modulus. The schedule specifies only scalars and leaves the
actual choice of sites to the geometric argument.
-/

namespace SunTail

def Net (k G X U V : ℕ) : Prop :=
  ∀ D : ℕ, G ∣ D → D ∣ (k-1).factorial →
    ∃ W : ℕ, SunNets.Cover X V W D ∧ ∀ A : ℕ, A*U ≤ D → X*A ≤ W

/-- The first s steps are exterior. The last exterior step can use any
large enough shrinkage, permitting convenient integer rounding. -/
def Step (k s g i A X V f : ℕ) : Prop :=
  0 < X ∧ 2 ≤ f ∧ 2*X ≤ (f-1)*A ∧
  if i < s then
    32*V ≤ A ∧ 60*(f-1) ≤ X ∧
      (if i+1 < s then 10 ≤ f else 4*k ≤ g*f)
  else
    f = 2 ∧ 16*V ≤ A ∧ 16*k ≤ X*(g+2*(i-s))

/-- D i is the required minimum modulus at rank i, including the nested
region. A certificate may stop at any stage, even before using any pair. -/
inductive Scalar (k G T s g J : ℕ) (D : ℕ → ℕ) : ℕ → ℕ → Prop
  | done {i A : ℕ} (cap : 2*k*A+2 ≤ T) : Scalar k G T s g J D i A
  | step {i A X U V f : ℕ} (room : i < s+J) (net : Net k G X U V)
      (legal : Step k s g i A X V f) (fits : A*U ≤ D i)
      (tail : Scalar k G T s g J D (i+1) (f*A/X)) : Scalar k G T s g J D i A

/-- All digits preceding the final radix z are stored in the list. -/
def Radices (k G z : ℕ) : ℕ → List ℕ → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ ∀ a : ℕ, 0 < a → a ≤ z → a*P ∣ G
  | P, b::bs => 2 ≤ b ∧ (∀ a : ℕ, 0 < a → a < 2*b → a*P ∣ G) ∧
      Radices k G z (b*P) bs

theorem net_strengthen {k G G' X U V : ℕ} (h : Net k G X U V) (div : G ∣ G') :
    Net k G' X U V := fun D g => h D (div.trans g)

#print axioms SunTail.net_strengthen
end SunTail
