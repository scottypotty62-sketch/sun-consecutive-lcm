import SunAdaptive22
import SunRoute22

/-! # Supplying every leaf at length 22

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust22
open SunCases
set_option maxHeartbeats 2000000

theorem jobs22 : Jobs 22 family22 := by
  unfold Jobs
  simp only [family22, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case22_1, case22_2, case22_3, case22_4, case22_5, case22_6, case22_7, case22_8, case22_9, case22_11, case22_13, case22_14, case22_15, case22_16, case22_32, case22_33, case22_77, case22_88, case22_128, case22_132, case22_484, case22_3872⟩

theorem at22 : SunExact.BlockAt 22 := adaptive22 jobs22

end SunAdjust22
#print axioms SunAdjust22.at22
