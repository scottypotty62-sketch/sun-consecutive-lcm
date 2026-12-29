import SunCriterion

/-!
# A lower bound on a known owner payment

If fixed sites have already consumed at least D units, the first
ordinary denominator need only cover residual masses up to T−D.
The approximation error and centered moment inequality still use
the full slope T. Taking D = 0 gives the usual initial inequalities.
-/

namespace Sun17Criterion
open SunMiddle SunBlock SunTotals

def fullMass (k C : ℕ) := C+k+2*1450

def fullSkew (k Z : ℕ) := Z+(k-1)*(k+2*1450)

def HighLayout (k S W e C Z D : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    D ≤ mass fixed → Centered (k-1) C Z fixed → Close (k-1) n r S W e →
    Block k n (SunExact.G k)

theorem chooseHighBlock {k n r S W e C Z D : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed) (spent : D ≤ mass fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : HighLayout k S W e C Z D (fixed.map Prod.fst)) :
    Block k n (SunExact.G k) :=
  layout rfl hr small already guarded spent center near

def HighA (k W T e C Z lam twiceQ D : ℕ) : Prop :=
  100*C + lam*(T-D) ≤ 100*T ∧
  100*(e*T+W*Z) + W*(100-twiceQ)*(k-1)*C ≤ W*(100-twiceQ)*(k-1)*T

def High (k W T P lam twiceQ D : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < W →
    HighA k W T e (fullMass k C) (fullSkew k Z) lam twiceQ D →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    HighLayout k T W e C Z D paid

theorem highLayout {k W T P e C Z lam twiceQ D : ℕ} {paid : List ℕ}
    (hw : 0 < W) (h : HighA k W T e (fullMass k C) (fullSkew k Z) lam twiceQ D)
    (cert : High k W T P lam twiceQ D)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    HighLayout k T W e C Z D paid := cert hw h nd bd few

#print axioms chooseHighBlock
#print axioms highLayout
end Sun17Criterion
