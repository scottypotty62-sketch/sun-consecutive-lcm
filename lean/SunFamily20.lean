import SunJump20

/-!
# Adaptive certificates at length 20

The binary case split is also available as a theorem so that large
subtrees can be checked separately. Neither branch can be omitted.
-/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def family20 : Family := ⟨9932111872,8,348776576,524288,57,[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)],[(1, 8), (2, 7), (3, 7), (4, 7), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6), (11, 6), (12, 6), (21, 6), (32, 6), (33, 6), (64, 6), (288, 5)]⟩

theorem safe20 : Safe 20 family20 := by decide +kernel

def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 20 family20 i t xs = true

theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

theorem sole {i : ℕ} (a : Pass i (start family20.fields)) :
    Covered 20 family20 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust20
#print axioms SunAdjust20.safe20
#print axioms SunAdjust20.branch
