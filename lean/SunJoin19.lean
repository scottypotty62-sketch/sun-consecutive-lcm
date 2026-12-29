import SunAdaptive19
import SunRoute19

/-! # Supplying every leaf at length 19

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust19
open SunCases
set_option maxHeartbeats 1900000

theorem jobs19 : Jobs 19 family19 := by
  unfold Jobs
  simp only [family19, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case19_1, case19_2, case19_3, case19_4, case19_5, case19_6, case19_7, case19_8, case19_9, case19_10, case19_11, case19_12, case19_13, case19_14, case19_15, case19_16, case19_17, case19_18, case19_19, case19_20, case19_21, case19_22, case19_23⟩

theorem at19 : SunExact.BlockAt 19 := adaptive19 jobs19

end SunAdjust19
#print axioms SunAdjust19.at19
