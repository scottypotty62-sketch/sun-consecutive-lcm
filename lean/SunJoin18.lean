import SunAdaptive18
import SunRoute18

/-! # Supplying every leaf at length 18

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust18
open SunCases
set_option maxHeartbeats 1800000

theorem jobs18 : Jobs 18 family18 := by
  unfold Jobs
  simp only [family18, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case18_1, case18_2, case18_3, case18_4, case18_5, case18_6, case18_7, case18_8, case18_9, case18_10, case18_11, case18_12, case18_13, case18_14, case18_15, case18_16, case18_17, case18_18, case18_19, case18_20⟩

theorem at18 : SunExact.ExactAt 18 := SunRelax.exact18 (adaptive18 jobs18)

end SunAdjust18
#print axioms SunAdjust18.at18
