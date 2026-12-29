import SunJump18

/-!
# Adaptive certificates at length 18

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family18 : Family := ⟨402653184,6,18859677,131072,49,[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)],76,77,[⟨1,1,6,76,77,0⟩, ⟨5,3,5,56,70,0⟩, ⟨2,1,6,80,79,0⟩, ⟨3,1,5,56,70,0⟩, ⟨4,1,4,52,67,0⟩, ⟨5,1,4,52,67,0⟩, ⟨6,1,4,52,67,268435456⟩, ⟨64,1,3,42,58,4294967296⟩, ⟨72,1,3,42,58,7516192768⟩, ⟨3,2,6,80,79,0⟩, ⟨5,2,5,56,70,0⟩, ⟨9,2,4,52,67,0⟩, ⟨4,3,6,76,77,0⟩, ⟨5,3,6,80,79,0⟩, ⟨7,3,5,56,70,0⟩, ⟨8,3,5,56,70,0⟩, ⟨10,3,5,56,70,0⟩, ⟨7,4,6,80,79,0⟩, ⟨9,4,5,56,70,0⟩, ⟨11,4,5,56,70,0⟩]⟩

theorem safe18 : Safe 18 family18 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 18 family18 i t xs = true

theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {i : ℕ} (a : Pass i (start family18.fields)) :
    Covered 18 family18 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust18
#print axioms SunAdjust18.safe18
#print axioms SunAdjust18.branch
