import SunJump19

/-!
# Adaptive certificates at length 19

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family19 : Family := ⟨1610612736,7,80014834,262144,53,[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)],75,82,[⟨1,1,7,75,82⟩, ⟨2,1,6,60,76⟩, ⟨3,1,5,60,74⟩, ⟨4,1,5,60,74⟩, ⟨5,1,5,60,74⟩, ⟨6,1,5,60,74⟩, ⟨7,1,5,60,74⟩, ⟨8,1,5,60,74⟩, ⟨9,1,5,60,74⟩, ⟨11,1,5,60,74⟩, ⟨15,1,5,60,74⟩, ⟨16,1,5,60,74⟩, ⟨32,1,5,60,74⟩, ⟨48,1,4,75,63⟩, ⟨192,1,3,50,60⟩, ⟨3,2,6,60,76⟩, ⟨5,2,6,60,76⟩, ⟨4,3,6,60,76⟩, ⟨5,3,6,60,76⟩, ⟨7,3,6,60,76⟩, ⟨8,3,6,60,76⟩, ⟨10,3,5,60,74⟩, ⟨64,3,5,60,74⟩]⟩

theorem safe19 : Safe 19 family19 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 19 family19 i t xs = true

theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {i : ℕ} (a : Pass i (start family19.fields)) :
    Covered 19 family19 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust19
#print axioms SunAdjust19.safe19
#print axioms SunAdjust19.branch
