import SunFamily28

/-! # Check the anchor positions from 0 to 27 at length 28 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules28_0_28 : List Tree := [
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 12 8)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 11 8)))) (.move 7 12 8))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 4 11 8))) (.test 13 1 (.test 17 1 .keep (.move 4 11 8)) (.test 17 1 (.test 19 1 .keep (.move 4 10 8)) (.move 4 11 8)))) (.move 7 12 8)) (.test 7 1 (.move 2 8 8) (.move 21 13 8))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 12 8)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 11 8)))) (.move 7 12 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 11 8)))) (.move 7 12 8)) (.test 7 1 (.move 2 8 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 7 12 8))) (.test 5 2 (.test 7 1 .keep (.move 7 12 8)) (.test 7 1 (.move 2 8 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 7 12 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 11 8)))) (.move 7 12 8)) (.test 7 1 (.move 2 8 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 7 12 8)) (.test 7 1 (.move 2 9 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 7 12 8)) (.test 7 1 (.move 2 9 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 10 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 10 8) (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 13 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 17 8) (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 17 8) (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 7 15 8)) (.test 7 1 (.move 2 18 8) (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.move 7 15 8)) (.test 7 1 (.move 2 18 8) (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 7 15 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 16 8)))) (.move 7 15 8)) (.test 7 1 (.move 2 19 8) (.move 21 14 8))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.move 7 15 8))) (.test 5 2 (.test 7 1 .keep (.move 7 15 8)) (.test 7 1 (.move 2 19 8) (.move 21 14 8))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 15 8)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 16 8)))) (.move 7 15 8))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 16 8)))) (.move 7 15 8)) (.test 7 1 (.move 2 19 8) (.move 21 14 8))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 15 8)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 4 16 8)))) (.move 7 15 8))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 4 16 8))) (.test 13 1 (.test 17 1 .keep (.move 4 16 8)) (.test 17 1 (.test 19 1 .keep (.move 4 17 8)) (.move 4 16 8)))) (.move 7 15 8)) (.test 7 1 (.move 2 19 8) (.move 21 14 8)))))]

theorem checked28_0_28 : Covered 28 family28 0 28 :=
  run_ok (ts := rules28_0_28) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked28_0_28
