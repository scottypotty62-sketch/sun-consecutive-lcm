import SunFamily26

/-! # Check the anchor positions from 22 to 25 at length 26 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules26_22_26 : List Tree := [
  (.test 2 4 .keep (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 14 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.move 2 18 9))) (.test 11 1 (.move 2 18 9) (.move 2 17 9))) (.test 7 1 (.move 3 15 8) (.test 11 1 (.move 7 14 8) (.move 77 13 8)))))),
  (.test 2 4 (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 3 16 8))))))) (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 14 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 19 9)) (.test 11 1 (.move 2 18 9) (.move 2 17 9))) (.test 7 1 (.move 3 15 8) (.test 11 1 (.move 7 14 8) (.move 77 13 8)))))),
  (.test 2 4 (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 (.test 17 1 .keep (.move 3 16 8)) (.test 17 1 (.test 19 1 .keep (.move 3 16 8)) (.move 3 16 8))))))) (.test 3 2 (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.move 2 19 9)))) (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.move 2 19 9))) (.move 7 14 8))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 19 9)) (.move 2 19 9)) (.test 11 1 (.move 2 18 9) (.test 13 1 (.move 2 18 9) (.test 17 1 (.move 2 18 9) (.move 3 15 8))))) (.test 7 1 (.move 3 15 8) (.test 11 1 (.move 7 14 8) (.move 77 13 8)))))),
  (.test 2 4 (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 9 15 8)))) (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 16 8))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 3 17 8)) (.move 3 16 8)) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 3 17 8)) (.move 3 17 8)) (.move 3 16 8))))))) (.test 3 2 (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.move 2 19 9)))) (.test 7 1 (.test 11 1 .keep (.test 13 1 (.test 17 1 .keep (.move 2 19 9)) (.move 2 19 9))) (.move 7 14 8))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 19 9)) (.move 2 19 9)) (.test 11 1 (.move 2 19 9) (.test 13 1 (.move 2 19 9) (.test 17 1 (.move 2 19 9) (.move 7 14 8))))) (.test 7 1 (.move 9 14 8) (.test 11 1 (.move 7 14 8) (.move 77 13 8))))))]

theorem checked26_22_26 : Covered 26 family26 22 26 :=
  run_ok (ts := rules26_22_26) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked26_22_26
