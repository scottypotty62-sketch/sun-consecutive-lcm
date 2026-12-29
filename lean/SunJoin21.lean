import SunAdaptive21
import SunRoute21

/-! # Supplying every leaf at length 21

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust21
open SunCases
set_option maxHeartbeats 2000000

theorem jobs21 : Jobs 21 family21 := by
  unfold Jobs
  simp only [family21, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case21_1, case21_2, case21_3, case21_4, case21_5, case21_6, case21_7, case21_8, case21_9, case21_10, case21_11, case21_12, case21_13, case21_14, case21_15, case21_16, case21_17, case21_18, case21_21, case21_32, case21_33, case21_42, case21_49, case21_64, case21_72, case21_77, case21_128, case21_1024, case21_1152⟩

theorem at21 : SunExact.BlockAt 21 := adaptive21 jobs21

end SunAdjust21
#print axioms SunAdjust21.at21
