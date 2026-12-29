import SunFamily26

/-! # Check the anchor positions from 0 to 21 at length 26 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules26_0_22 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 9 10 8)))) (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 3 9 8))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 3 8 8)) (.move 3 9 8)) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 3 8 8)) (.move 3 8 8)) (.move 3 9 8))))))) (.test 3 2 (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.move 2 6 9)))) (.test 7 1 (.test 11 1 .keep (.test 13 1 (.test 17 1 .keep (.move 2 6 9)) (.move 2 6 9))) (.move 7 11 8))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 6 9)) (.move 2 6 9)) (.test 11 1 (.move 2 6 9) (.test 13 1 (.move 2 6 9) (.test 17 1 (.move 2 6 9) (.move 7 11 8))))) (.test 7 1 (.move 9 11 8) (.test 11 1 (.move 7 11 8) (.move 77 12 8)))))),
  (.test 2 4 (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 (.test 17 1 .keep (.move 3 9 8)) (.test 17 1 (.test 19 1 .keep (.move 3 9 8)) (.move 3 9 8))))))) (.test 3 2 (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.move 2 6 9)))) (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.move 2 6 9))) (.move 7 11 8))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 6 9)) (.move 2 6 9)) (.test 11 1 (.move 2 7 9) (.test 13 1 (.move 2 7 9) (.test 17 1 (.move 2 7 9) (.move 3 10 8))))) (.test 7 1 (.move 3 10 8) (.test 11 1 (.move 7 11 8) (.move 77 12 8)))))),
  (.test 2 4 (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 3 9 8))))))) (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 11 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 2 6 9)) (.test 11 1 (.move 2 7 9) (.move 2 8 9))) (.test 7 1 (.move 3 10 8) (.test 11 1 (.move 7 11 8) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 11 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.move 2 7 9))) (.test 11 1 (.move 2 7 9) (.move 2 8 9))) (.test 7 1 (.move 3 10 8) (.test 11 1 (.move 7 11 8) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 11 8))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 7 9)) (.move 2 7 9)) (.move 2 8 9))) (.test 7 1 (.move 3 10 8) (.test 11 1 (.move 3 11 8) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 11 8))) (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.move 2 9 9))) (.test 7 1 (.move 2 10 9) (.test 11 1 (.move 3 11 8) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 (.test 7 1 .keep (.move 2 10 9)) (.test 7 1 (.move 2 10 9) (.test 11 1 (.move 3 11 8) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 (.test 7 1 .keep (.move 2 10 9)) (.test 7 1 (.move 2 10 9) (.test 11 1 (.move 3 11 8) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 (.test 7 1 .keep (.move 2 10 9)) (.test 7 1 (.move 2 10 9) (.test 11 1 (.move 2 11 9) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 (.move 2 11 9) (.test 11 1 (.move 2 11 9) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 11 9) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 12 9) (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 (.move 2 11 9) (.test 11 1 .keep (.move 77 12 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 (.move 2 14 9) (.test 11 1 .keep (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 13 9) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 14 9) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 .keep (.test 7 1 (.move 2 14 9) (.test 11 1 (.move 2 14 9) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 (.test 7 1 .keep (.move 2 15 9)) (.test 7 1 (.move 2 15 9) (.test 11 1 (.move 2 14 9) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 (.test 7 1 .keep (.move 2 15 9)) (.test 7 1 (.move 2 15 9) (.test 11 1 (.move 3 14 8) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 .keep (.test 5 2 (.test 7 1 .keep (.move 2 15 9)) (.test 7 1 (.move 2 15 9) (.test 11 1 (.move 3 14 8) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 14 8))) (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.move 2 16 9))) (.test 7 1 (.move 2 15 9) (.test 11 1 (.move 3 14 8) (.move 77 13 8)))))),
  (.test 2 4 .keep (.test 3 2 (.test 5 2 .keep (.test 7 1 .keep (.move 7 14 8))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 18 9)) (.move 2 18 9)) (.move 2 17 9))) (.test 7 1 (.move 3 15 8) (.test 11 1 (.move 3 14 8) (.move 77 13 8))))))]

theorem checked26_0_22 : Covered 26 family26 0 22 :=
  run_ok (ts := rules26_0_22) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked26_0_22
