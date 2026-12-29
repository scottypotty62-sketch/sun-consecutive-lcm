import SunAdaptive31
import SunRoute31

/-! # Supplying every leaf at length 31

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs31 : Jobs 31 family31 := by
  unfold Jobs
  simp only [family31, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case31_1, case31_2, case31_4, case31_7⟩

theorem at31 : SunExact.BlockAt 31 := adaptive31 jobs31

end SunAdjust
#print axioms SunAdjust.at31
