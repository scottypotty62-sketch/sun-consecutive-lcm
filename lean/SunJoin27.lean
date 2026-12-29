import SunAdaptive27
import SunRoute27

/-! # Supplying every leaf at length 27

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs27 : Jobs 27 family27 := by
  unfold Jobs
  simp only [family27, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case27_1, case27_2, case27_3, case27_4, case27_77⟩

theorem at27 : SunExact.BlockAt 27 := adaptive27 jobs27

end SunAdjust
#print axioms SunAdjust.at27
