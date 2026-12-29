import SunAdaptive23
import SunRoute23

/-! # Supplying every leaf at length 23

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs23 : Jobs 23 family23 := by
  unfold Jobs
  simp only [family23, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case23_1, case23_2, case23_3, case23_4, case23_5, case23_6, case23_7, case23_11, case23_32, case23_77, case23_88, case23_3872⟩

theorem at23 : SunExact.BlockAt 23 := adaptive23 jobs23

end SunAdjust
#print axioms SunAdjust.at23
