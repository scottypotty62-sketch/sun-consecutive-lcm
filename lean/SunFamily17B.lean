import SunGate17

/-!
# Adaptive certificates at length 17

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family17 : Family := ⟨23592960,6,4611000,27680,45,[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1)],63,57,[⟨2,1,5,62,72,0⟩, ⟨27,10,5,62,72,0⟩, ⟨8,1,4,55,70,31457280⟩, ⟨8,3,5,62,72,0⟩, ⟨5,2,5,62,72,0⟩, ⟨5,1,4,55,70,0⟩, ⟨90,1,3,48,62,1509949440⟩, ⟨8,5,5,62,72,0⟩, ⟨9,4,5,62,72,0⟩, ⟨16,9,5,62,72,0⟩, ⟨15,2,4,55,70,19660800⟩, ⟨4,9,5,62,72,0⟩, ⟨7,9,5,62,72,0⟩]⟩

theorem safe17 : Safe 17 family17 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 17 family17 i t xs = true

theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {i : ℕ} (a : Pass i (start family17.fields)) :
    Covered 17 family17 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust17B
#print axioms SunAdjust17B.safe17
#print axioms SunAdjust17B.branch
