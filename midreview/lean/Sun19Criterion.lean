import SunCriterion

/-!
# Explicit interface for the extra length 19 cases

The shorter lengths need different startup constants. The local
implication below quantifies over every possible initial assignment,
including its owner payments. A later module supplies that implication
by constructing the same kind of affine route as at lengths 23–32.
-/

namespace SunMiddle
open SunBlock SunTotals

def Layout19 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Block k n (SunExact.G k)

theorem chooseBlock19 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout19 k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) :=
  layout rfl hr small already guarded center near

#print axioms chooseBlock19
end SunMiddle

namespace Sun19Criterion
open SunMiddle SunAffine
set_option maxHeartbeats 1800000

def fullMass (k C : ℕ) := C+k+2*3300

def fullSkew (k Z : ℕ) := Z+(k-1)*(k+2*3300)

def A (k W T e C Z lam twiceQ : ℕ) : Prop :=
  100*C + lam*T ≤ 100*T ∧
  100*(e*T+W*Z) + W*(100-twiceQ)*(k-1)*C ≤ W*(100-twiceQ)*(k-1)*T

def Local (k W T P lam twiceQ : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < W →
    A k W T e (fullMass k C) (fullSkew k Z) lam twiceQ →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    Layout19 k T W e C Z paid

theorem layout {k W T P e C Z lam twiceQ : ℕ} {paid : List ℕ}
    (hw : 0 < W) (h : A k W T e (fullMass k C) (fullSkew k Z) lam twiceQ)
    (cert : Local k W T P lam twiceQ)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout19 k T W e C Z paid := cert hw h nd bd few

#print axioms layout
end Sun19Criterion
