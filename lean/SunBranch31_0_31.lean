import SunFamily31

/-! # Check the anchor positions from 0 to 30 at length 31 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules31_0_31 : List Tree := [
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 13 9)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.move 4 12 9)))) (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 4 12 9))) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 2 8 9)) (.move 4 12 9)) (.move 7 14 9)))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.move 4 12 9))))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 4 12 9))) (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9)) (.test 17 1 (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 8 9)) (.move 2 8 9)) (.move 4 12 9)) (.move 7 14 9))))) (.test 7 1 (.move 2 8 9) (.move 7 13 9))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 13 9)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9)))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.move 4 12 9))))) (.test 11 1 (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9)) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 2 8 9)) (.move 4 12 9)) (.move 7 14 9))))) (.test 7 1 (.move 2 8 9) (.move 7 13 9))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 14 9)))))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 14 9))) (.test 13 1 (.test 17 1 .keep (.move 7 14 9)) (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9))))) (.test 7 1 (.move 2 9 9) (.move 7 13 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 4 12 9)) (.move 7 14 9))))) (.test 7 1 (.move 2 9 9) (.move 7 13 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 14 9))))) (.test 7 1 (.move 2 10 9) (.move 7 13 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 10 9) (.move 7 14 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 11 9) (.move 7 14 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 14 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 14 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 14 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 14 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 14 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 14 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 15 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 15 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 15 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 15 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 4 16 9)))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 20 9) (.move 7 16 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 (.move 2 20 9) (.move 7 16 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 16 9))))) (.test 7 1 (.move 2 21 9) (.move 7 17 9))))),
  (.test 2 4 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9))))) (.test 7 1 (.move 2 21 9) (.move 7 17 9))))),
  (.test 2 4 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 7 16 9)))))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 16 9))) (.test 13 1 (.test 17 1 .keep (.move 7 16 9)) (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9))))) (.test 7 1 (.move 2 22 9) (.move 7 17 9))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 17 9)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9)))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.move 4 18 9))))) (.test 11 1 (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9)) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 2 22 9)) (.move 4 18 9)) (.move 7 16 9))))) (.test 7 1 (.move 2 22 9) (.move 7 17 9))))),
  (.test 2 4 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 17 9)))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.move 4 18 9)))) (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 4 18 9))) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 2 22 9)) (.move 4 18 9)) (.move 7 16 9)))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.move 4 18 9))))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 4 18 9))) (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 4 18 9)) (.move 7 16 9)) (.test 17 1 (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 23 9)) (.move 2 22 9)) (.move 4 18 9)) (.move 7 16 9))))) (.test 7 1 (.move 2 23 9) (.move 7 17 9)))))]

theorem checked31_0_31 : Covered 31 family31 0 31 :=
  run_ok (ts := rules31_0_31) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked31_0_31
