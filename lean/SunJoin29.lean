import SunAdaptive29
import SunRoute29

/-! # Supplying every leaf at length 29

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs29 : Jobs 29 family29 := by
  unfold Jobs
  simp only [family29, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case29_1, case29_2, case29_3, case29_4, case29_11⟩

theorem at29 : SunExact.BlockAt 29 := adaptive29 jobs29

end SunAdjust
#print axioms SunAdjust.at29
