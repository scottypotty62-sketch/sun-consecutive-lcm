import SunProfileKernel

/-! Composition of checked angular sectors. -/

namespace SunProfile

def Tiles (p : Grid) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → ∃ code : Nat, tile p i code = true

theorem one {p : Grid} {i code : Nat} (ok : tile p i code = true) :
    Tiles p i (i+1) := by
  intro j hj hl
  have e : j=i := by omega
  subst j
  exact ⟨code,ok⟩

theorem join {p : Grid} {a b c : Nat} (l : Tiles p a b) (r : Tiles p b c) :
    Tiles p a c := by
  intro i lo hi
  by_cases h : i<b
  · exact l i lo h
  · exact r i (by omega) hi

#print axioms SunProfile.one
#print axioms SunProfile.join
end SunProfile
