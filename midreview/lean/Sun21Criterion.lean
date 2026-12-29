import SunCriterion

/-!
# Explicit interface for the extra length 21 cases

The shorter lengths need different startup constants. The local
implication below quantifies over every possible initial assignment,
including its owner payments. A later module supplies that implication
by constructing the same kind of affine route as at lengths 23–32.
-/

namespace SunMiddle
open SunBlock SunTotals

def Layout21 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Block k n (SunExact.G k)

theorem chooseBlock21 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout21 k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) :=
  layout rfl hr small already guarded center near

#print axioms chooseBlock21
end SunMiddle

namespace Sun21Criterion
open SunMiddle SunAffine
set_option maxHeartbeats 1800000

def lam (_k m : ℕ) : ℕ :=
  if m=1 then 80 else if m ≤ 4 then 71 else if m ≤ 16 then 80 else if m ≤ 32 then 86 else 61

def twiceQ (_k m : ℕ) : ℕ :=
  if m=1 then 86 else if m ≤ 4 then 85 else if m ≤ 16 then 86 else if m ≤ 32 then 89 else 83

def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

def Local (k m S P : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < m →
    A k m S e (fullMass k C) (fullSkew k Z) →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    Layout21 k S m e C Z paid

theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m) (h : A k m S e (fullMass k C) (fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout21 k S m e C Z paid := cert hm h nd bd few

#print axioms layout
end Sun21Criterion
