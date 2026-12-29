import SunAdaptive25
import SunRoute25

/-! # Supplying every leaf at length 25

Numerical data in the two certificates agree by definitional equality.
Each local schedule supplies a proof at precisely the scale and occupation
count required by the distinct prime selection.
-/

namespace SunAdjust
open SunCases
set_option maxHeartbeats 2000000

theorem jobs25 : Jobs 25 family25 := by
  unfold Jobs
  simp only [family25, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case25_1, case25_2, case25_3, case25_4, case25_5, case25_7, case25_9, case25_10, case25_22, case25_88, case25_1210⟩

theorem at25 : SunExact.BlockAt 25 := adaptive25 jobs25

end SunAdjust
#print axioms SunAdjust.at25
