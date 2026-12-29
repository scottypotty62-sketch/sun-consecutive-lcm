import SunFamily30

/-! # Check the anchor positions from 0 to 29 at length 30 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules30_0_30 : List Tree := [
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 13 8))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 7 9))) (.test 19 1 (.test 23 1 .keep (.move 2 7 9)) (.move 7 13 8))))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 7 9)))))) (.test 11 1 (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 7 9))) (.test 19 1 (.test 23 1 .keep (.move 2 7 9)) (.move 7 13 8)))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 7 9))) (.test 19 1 (.test 23 1 .keep (.move 2 7 9)) (.move 7 13 8))) (.test 17 1 (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 7 9)) (.move 2 7 9)) (.test 23 1 (.test 29 1 .keep (.move 2 7 9)) (.move 2 7 9))) (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 7 9)) (.move 2 7 9)) (.move 7 13 8)))))) (.test 7 1 (.move 2 7 9) (.test 11 1 (.move 2 7 9) (.test 13 1 (.move 2 8 9) (.test 17 1 (.move 2 8 9) (.move 7 13 8)))))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 14 8)))))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 14 8))) (.test 13 1 (.test 17 1 .keep (.move 7 14 8)) (.test 17 1 (.test 19 1 .keep (.move 7 14 8)) (.move 7 14 8))))) (.test 7 1 (.move 2 8 9) (.move 7 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 7 14 8)) (.move 7 14 8))))) (.test 7 1 (.move 2 8 9) (.move 7 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 14 8))))) (.test 7 1 (.move 2 9 9) (.move 7 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 9 9) (.move 7 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 10 9) (.move 7 14 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 11 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 11 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 11 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 12 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 12 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 13 9)))),
  .keep,
  .keep,
  .keep,
  .keep,
  .keep,
  .keep,
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 17 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 17 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 18 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 18 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 18 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 19 9) (.move 7 15 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 20 9) (.move 7 15 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 15 8))))) (.test 7 1 (.move 2 20 9) (.move 7 15 8))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 7 15 8)) (.move 7 15 8))))) (.test 7 1 (.move 2 21 9) (.move 7 15 8))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 15 8)))))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 15 8))) (.test 13 1 (.test 17 1 .keep (.move 7 15 8)) (.test 17 1 (.test 19 1 .keep (.move 7 15 8)) (.move 7 15 8))))) (.test 7 1 (.move 2 21 9) (.move 7 15 8))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 16 8))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 9))) (.test 19 1 (.test 23 1 .keep (.move 2 22 9)) (.move 7 16 8))))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 9)))))) (.test 11 1 (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 9))) (.test 19 1 (.test 23 1 .keep (.move 2 22 9)) (.move 7 16 8)))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 9))) (.test 19 1 (.test 23 1 .keep (.move 2 22 9)) (.move 7 16 8))) (.test 17 1 (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 22 9)) (.move 2 22 9)) (.test 23 1 (.test 29 1 .keep (.move 2 22 9)) (.move 2 22 9))) (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 22 9)) (.move 2 22 9)) (.move 7 16 8)))))) (.test 7 1 (.move 2 22 9) (.test 11 1 (.move 2 22 9) (.test 13 1 (.move 2 21 9) (.test 17 1 (.move 2 21 9) (.move 7 16 8))))))))]

theorem checked30_0_30 : Covered 30 family30 0 30 :=
  run_ok (ts := rules30_0_30) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked30_0_30
