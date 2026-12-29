import SunAdaptive24
import SunRoute24

/-! # Supplying every leaf at length 24

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs24 : Jobs 24 family24 := by
  unfold Jobs
  simp only [family24, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case24_1, case24_2, case24_3, case24_4, case24_5, case24_7, case24_9, case24_11, case24_15, case24_22, case24_24, case24_63, case24_65, case24_784, case24_3025⟩

theorem at24 : SunExact.BlockAt 24 := adaptive24 jobs24

end SunAdjust
#print axioms SunAdjust.at24
