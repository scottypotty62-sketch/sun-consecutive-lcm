import Sun17Criterion
import SunRelax17

/-! Conditional length-17 startup with a single site restricted at prime 13. -/

namespace Sun17Criterion
open SunMiddle SunBlock SunTotals SunRelax

def WeakLayout (k S W e C Z D : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → Safe r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected17 k r fixed →
    D ≤ mass fixed → Centered (k-1) C Z fixed → Close (k-1) n r S W e →
    Flex17 k n (SunExact.G k)

theorem chooseWeakBlock {k n r S W e C Z D : ℕ} {fixed : List Row}
    (hr : 0 < r) (safe : Safe r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected17 k r fixed) (spent : D ≤ mass fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : WeakLayout k S W e C Z D (fixed.map Prod.fst)) :
    Flex17 k n (SunExact.G k) :=
  layout rfl hr safe small already guarded spent center near

def Weak (k W T P lam twiceQ D : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < W →
    HighA k W T e (fullMass k C) (fullSkew k Z) lam twiceQ D →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    WeakLayout k T W e C Z D paid

theorem weakLayout {k W T P e C Z lam twiceQ D : ℕ} {paid : List ℕ}
    (hw : 0 < W) (h : HighA k W T e (fullMass k C) (fullSkew k Z) lam twiceQ D)
    (cert : Weak k W T P lam twiceQ D)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    WeakLayout k T W e C Z D paid := cert hw h nd bd few

#print axioms chooseWeakBlock
#print axioms weakLayout
end Sun17Criterion
