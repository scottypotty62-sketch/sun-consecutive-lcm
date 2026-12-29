import SunAdaptive20
import SunRoute20

/-! # Supplying every leaf at length 20

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust20
open SunCases
set_option maxHeartbeats 2000000

theorem jobs20 : Jobs 20 family20 := by
  unfold Jobs
  simp only [family20, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case20_1, case20_2, case20_3, case20_4, case20_5, case20_6, case20_7, case20_8, case20_9, case20_11, case20_12, case20_21, case20_32, case20_33, case20_64, case20_288⟩

theorem at20 : SunExact.BlockAt 20 := adaptive20 jobs20

end SunAdjust20
#print axioms SunAdjust20.at20
