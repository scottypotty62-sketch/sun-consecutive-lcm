import SunAdaptive32
import SunRoute32

/-! # Supplying every leaf at length 32

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs32 : Jobs 32 family32 := by
  unfold Jobs
  simp only [family32, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case32_1, case32_2, case32_3⟩

theorem at32 : SunExact.BlockAt 32 := adaptive32 jobs32

end SunAdjust
#print axioms SunAdjust.at32
