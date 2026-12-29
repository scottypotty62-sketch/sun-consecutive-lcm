import SunFamily29

/-! # Check the anchor positions from 0 to 28 at length 29 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules29_0_29 : List Tree := [
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 3 10 8)) (.move 11 13 7))))))) (.test 3 3 (.test 5 2 .keep (.move 2 6 9)) (.test 5 2 (.move 2 7 9) (.test 7 1 (.move 2 7 9) (.test 11 1 (.move 4 11 8) (.move 11 13 7)))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 11 13 7))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 2 7 9))) (.test 5 2 (.move 2 7 9) (.test 7 1 (.move 2 8 9) (.test 11 1 (.move 4 11 8) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 2 7 9))) (.test 5 2 (.move 2 7 9) (.test 7 1 (.move 2 8 9) (.test 11 1 (.move 4 11 8) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 2 10 9))) (.test 5 2 (.test 7 1 .keep (.move 2 9 9)) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 4 11 8) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 9 9)) (.test 7 1 (.move 2 9 9) (.test 11 1 (.move 4 12 8) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 10 9)) (.test 7 1 (.move 2 10 9) (.test 11 1 (.move 2 11 9) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 10 9) (.test 11 1 (.move 2 11 9) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 11 9) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 11 9) (.move 11 13 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 12 9) (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 12 9) (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 16 9) (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 17 9) (.move 11 14 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 17 9) (.move 11 15 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.move 2 17 9) (.move 11 15 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 18 9) (.test 11 1 (.move 2 17 9) (.move 11 15 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 19 9)) (.test 7 1 (.move 2 19 9) (.test 11 1 (.move 4 16 8) (.move 11 15 7)))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 2 19 9)) (.test 7 1 (.move 2 19 9) (.test 11 1 (.move 4 17 8) (.move 11 15 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 2 21 9))) (.test 5 2 (.move 2 21 9) (.test 7 1 (.move 2 20 9) (.test 11 1 (.move 4 17 8) (.move 11 15 7)))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 2 21 9))) (.test 5 2 (.move 2 21 9) (.test 7 1 (.move 2 20 9) (.test 11 1 (.move 4 17 8) (.move 11 15 7)))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 11 15 7))))))) (.test 3 3 (.test 5 2 .keep (.move 2 22 9)) (.test 5 2 (.move 2 21 9) (.test 7 1 (.move 2 21 9) (.test 11 1 (.move 4 17 8) (.move 11 15 7)))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 3 18 8)) (.move 11 15 7))))))) (.test 3 3 (.test 5 2 .keep (.move 2 22 9)) (.test 5 2 (.move 2 21 9) (.test 7 1 (.move 2 21 9) (.test 11 1 (.move 4 18 8) (.move 11 15 7))))))]

theorem checked29_0_29 : Covered 29 family29 0 29 :=
  run_ok (ts := rules29_0_29) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked29_0_29
