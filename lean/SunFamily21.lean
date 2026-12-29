import SunJump21

/-!
# Adaptive certificates at length 21

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family21 : Family := ⟨34359738368,8,1559776268,2097152,62,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (7, 7), (8, 7), (9, 7), (10, 7), (11, 7), (12, 7), (13, 7), (14, 7), (15, 7), (16, 7), (17, 7), (18, 7), (21, 7), (32, 7), (33, 6), (42, 6), (49, 6), (64, 6), (72, 6), (77, 6), (128, 6), (1024, 5), (1152, 5)]⟩

theorem safe21 : Safe 21 family21 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 21 family21 i t xs = true

theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {i : ℕ} (a : Pass i (start family21.fields)) :
    Covered 21 family21 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust21
#print axioms SunAdjust21.safe21
#print axioms SunAdjust21.branch
