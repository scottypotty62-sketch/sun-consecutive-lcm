import SunAdaptive30
import SunRoute30

/-! # Supplying every leaf at length 30

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs30 : Jobs 30 family30 := by
  unfold Jobs
  simp only [family30, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case30_1, case30_2, case30_7⟩

theorem at30 : SunExact.BlockAt 30 := adaptive30 jobs30

end SunAdjust
#print axioms SunAdjust.at30
