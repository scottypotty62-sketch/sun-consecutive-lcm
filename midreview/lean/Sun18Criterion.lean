import SunCriterion
import SunFlex18

/-!
# Explicit interface for the extra length 18 cases

The shorter lengths need different startup constants. The local
implication below quantifies over every possible initial assignment,
including its owner payments. A later module supplies that implication
by constructing the same kind of affine route as at lengths 23–32.
-/

namespace Sun18Criterion

/-- Exclude the three residues where the free-site denominator could
fall below both of the certified interior supports. -/
def Safe (r : ℕ) : Prop :=
  (¬ 17 ∣ r) ∧ (¬ 17 ∣ r+4) ∧ (¬ 17 ∣ r+13)

end Sun18Criterion

namespace SunMiddle
open SunBlock SunTotals SunRelax Sun18Criterion

def Layout18 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → Safe r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected18 k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Flex18 k n (SunExact.G k)

theorem chooseBlock18 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (safe : Safe r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected18 k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout18 k S W e C Z (fixed.map Prod.fst)) : Flex18 k n (SunExact.G k) :=
  layout rfl hr safe small already guarded center near

#print axioms chooseBlock18
end SunMiddle

namespace Sun18Criterion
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
    Layout18 k T W e C Z paid

theorem layout {k W T P e C Z lam twiceQ : ℕ} {paid : List ℕ}
    (hw : 0 < W) (h : A k W T e (fullMass k C) (fullSkew k Z) lam twiceQ)
    (cert : Local k W T P lam twiceQ)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout18 k T W e C Z paid := cert hw h nd bd few

#print axioms layout
end Sun18Criterion
