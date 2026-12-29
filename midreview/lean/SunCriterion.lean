import SunRouting

/-!
# The integer startup test for lengths 23 through 32

W=m, and e is twice the scale times the error allowance. The integers
C and Z in A are the entire initial mass and doubled centered-moment
budgets. The layout theorem starts with owner-only C and Z and inserts
the remaining allowances automatically.
-/

namespace SunCriterion
open SunMiddle SunAffine
set_option maxHeartbeats 1400000

def lam (k m : ℕ) : ℕ :=
  if k = 25 then 80 else if k = 26 ∧ m = 77 then 43 else 61

def twiceQ (k _m : ℕ) : ℕ := if k = 25 then 86 else 83

def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

def region (k m S : ℕ) : Region :=
  let L := (twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

def Local (k m S P : ℕ) : Prop :=
  ∃ r : SunRouting.Route, r.shape.k=k ∧ P ≤ r.shape.P ∧ SunRouting.LegalRoute r ∧
    ∀ x, SunSpacing.Zone r.shape 0 x → r.entry 0 x = region k m S

theorem starts {k m S e C Z : ℕ} (hm : 0 < m) (h : A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : twiceQ k m ≤ 100 := by unfold twiceQ; split <;> decide
  have q' : (twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]

theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m)
    (h : A k m S e (SunMiddle.fullMass k C) (SunMiddle.fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    SunMiddle.Layout k S m e C Z paid := by
  obtain ⟨r,eq,pmax,ok,source⟩ := cert
  subst k
  apply SunRouting.obtainLayout ok _ nd bd (few.trans pmax)
  intro x hx
  rw [source x hx]
  exact starts hm h

#print axioms SunCriterion.starts
#print axioms SunCriterion.layout
end SunCriterion
