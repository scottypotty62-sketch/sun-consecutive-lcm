import SunAdaptive28
import SunRoute28

/-! # Supplying every leaf at length 28

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs28 : Jobs 28 family28 := by
  unfold Jobs
  simp only [family28, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case28_1, case28_2, case28_4, case28_7, case28_21⟩

theorem at28 : SunExact.BlockAt 28 := adaptive28 jobs28

end SunAdjust
#print axioms SunAdjust.at28
