import SunAdaptive17A
import SunAdaptive17B
import SunJump17
import SunRoute17

/-! # Length 17 with two admissible starting slopes -/
namespace SunAdjust17
open SunCases
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000

theorem jobsA : Jobs SunAdjust17A.family17 := by
  unfold Jobs
  simp only [SunAdjust17A.family17, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case17_1, case17_2, case17_5, case17_6, case17_7, case17_8, case17_9, case17_10, case17_11, case17_12, case17_13, case17_14, case17_15, case17_16, case17_17⟩

theorem jobsB : Jobs SunAdjust17B.family17 := by
  unfold Jobs
  simp only [SunAdjust17B.family17, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨case17_3, case17_4, case17_18, case17_19, case17_20, case17_21, case17_22, case17_23, case17_24, case17_25, case17_26, case17_27, case17_28, case17_29, case17_30⟩


theorem at17 : SunExact.ExactAt 17 :=
  full (a:=SunAdjust17A.family17) (b:=SunAdjust17B.family17) rfl rfl
    SunAdjust17A.safe17 SunAdjust17B.safe17 jobsA jobsB
    SunAdjust17A.adaptive17 SunAdjust17B.adaptive17

end SunAdjust17
#print axioms SunAdjust17.at17
