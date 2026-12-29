import SunFamily27

/-! # Check the anchor positions from 0 to 24 at length 27 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules27_0_25 : List Tree := [
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 10 8))) (.test 13 1 (.test 17 1 .keep (.move 3 10 8)) (.test 17 1 (.test 19 1 .keep (.move 3 9 8)) (.move 3 10 8))))))) (.test 3 3 (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.move 2 7 9)))) (.test 7 1 (.test 11 1 .keep (.move 2 6 9)) (.move 2 6 9))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 7 9)) (.move 2 7 9)) (.test 11 1 (.move 2 7 9) (.test 13 1 (.move 2 7 9) (.test 17 1 (.move 2 7 9) (.move 4 10 8))))) (.test 7 1 (.move 4 10 8) (.test 11 1 (.move 4 11 8) (.move 77 13 7)))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 (.test 17 1 .keep (.move 3 10 8)) (.test 17 1 (.test 19 1 .keep (.move 3 9 8)) (.move 3 10 8))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.move 2 7 9))) (.move 2 6 9))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 7 9)) (.test 11 1 (.move 2 7 9) (.move 2 8 9))) (.test 7 1 (.move 4 10 8) (.test 11 1 (.move 4 11 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 2 7 9)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 7 9)) (.test 11 1 (.move 2 7 9) (.move 2 8 9))) (.test 7 1 (.move 4 10 8) (.test 11 1 (.move 4 11 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 2 7 9)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 7 9)) (.test 11 1 (.move 2 7 9) (.move 2 8 9))) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 3 11 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 2 9 9)))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.move 2 9 9)) (.move 2 9 9))) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 3 11 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.move 2 9 9))) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 3 11 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 11 9)) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 3 11 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 11 9)) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 2 11 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 11 9)) (.test 7 1 (.move 2 11 9) (.test 11 1 (.move 2 11 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 11 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 12 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 13 9) (.test 11 1 .keep (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 15 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 15 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 15 9)) (.test 7 1 (.move 2 15 9) (.test 11 1 (.move 2 15 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 15 9)) (.test 7 1 (.move 2 15 9) (.test 11 1 (.move 2 15 9) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.move 2 17 9))) (.test 7 1 (.move 2 17 9) (.test 11 1 (.move 3 15 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.move 2 17 9))) (.test 7 1 (.move 2 17 9) (.test 11 1 (.move 3 15 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 2 17 9)))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.move 2 19 9) (.move 2 18 9))) (.test 7 1 (.move 2 17 9) (.test 11 1 (.move 3 15 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 2 17 9)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 19 9)) (.test 11 1 (.move 2 19 9) (.move 2 18 9))) (.test 7 1 (.move 2 17 9) (.test 11 1 (.move 3 15 8) (.move 77 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 2 20 9))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 19 9)) (.test 11 1 (.move 2 19 9) (.move 2 18 9))) (.test 7 1 (.move 4 16 8) (.test 11 1 (.move 4 15 8) (.move 77 13 7))))))]

theorem checked27_0_25 : Covered 27 family27 0 25 :=
  run_ok (ts := rules27_0_25) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked27_0_25
