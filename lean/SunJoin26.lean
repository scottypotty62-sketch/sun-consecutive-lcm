import SunAdaptive26
import SunRoute26

/-! # Supplying every leaf at length 26

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs26 : Jobs 26 family26 := by
  unfold Jobs
  simp only [family26, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case26_1, case26_2, case26_3, case26_7, case26_9, case26_77⟩

theorem at26 : SunExact.BlockAt 26 := adaptive26 jobs26

end SunAdjust
#print axioms SunAdjust.at26
