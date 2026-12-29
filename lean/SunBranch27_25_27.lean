import SunFamily27

/-! # Check the anchor positions from 25 to 26 at length 27 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules27_25_27 : List Tree := [
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 (.test 17 1 .keep (.move 3 16 8)) (.test 17 1 (.test 19 1 .keep (.move 3 17 8)) (.move 3 16 8))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.move 2 19 9))) (.move 2 20 9))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 19 9)) (.test 11 1 (.move 2 19 9) (.move 2 18 9))) (.test 7 1 (.move 4 16 8) (.test 11 1 (.move 4 15 8) (.move 77 13 7)))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 16 8))) (.test 13 1 (.test 17 1 .keep (.move 3 16 8)) (.test 17 1 (.test 19 1 .keep (.move 3 17 8)) (.move 3 16 8))))))) (.test 3 3 (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.move 2 20 9)))) (.test 7 1 (.test 11 1 .keep (.move 2 20 9)) (.move 2 20 9))) (.test 5 2 (.test 7 1 (.move 2 21 9) (.test 11 1 (.move 2 20 9) (.test 13 1 (.move 2 20 9) (.test 17 1 (.move 2 20 9) (.move 4 16 8))))) (.test 7 1 (.move 4 16 8) (.test 11 1 (.move 4 15 8) (.move 77 13 7))))))]

theorem checked27_25_27 : Covered 27 family27 25 27 :=
  run_ok (ts := rules27_25_27) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked27_25_27
