import SunGate17

/-!
# Adaptive certificates at length 17

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust17A
open SunAdjust SunAdjust17
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family17 : Family := ⟨47185920,6,4611000,27680,45,[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1)],63,57,[⟨2,1,4,55,70,0⟩, ⟨3,1,4,55,70,0⟩, ⟨1,1,5,62,72,0⟩, ⟨4,1,4,55,70,31457280⟩, ⟨4,3,5,62,72,0⟩, ⟨6,5,5,62,72,0⟩, ⟨3,2,5,80,85,0⟩, ⟨8,5,5,80,85,0⟩, ⟨48,1,3,80,85,1530920960⟩, ⟨7,5,5,62,72,0⟩, ⟨16,5,4,55,70,0⟩, ⟨5,6,5,62,72,0⟩, ⟨11,9,5,62,72,0⟩]⟩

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

end SunAdjust17A
#print axioms SunAdjust17A.safe17
#print axioms SunAdjust17A.branch
