import SunFamily23

/-! # Check the anchor positions from 5 to 5 at length 23 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules23_5_6 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 10 7))))))) (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.move 4 11 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 3 8 8) (.move 4 11 8)) (.move 4 11 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 2 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 4 10 8)) (.test 7 1 (.test 11 1 (.move 5 11 7) (.move 4 10 8)) (.move 4 10 8)))))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 2 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 4 11 8) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 4 11 8) (.move 77 11 6)) (.move 32 11 6))))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 2 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 4 11 8) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 4 11 8) (.move 77 11 6)) (.move 32 11 6))))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 2 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 4 11 8) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 4 11 8) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 2 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 4 11 8) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 4 11 8) (.move 77 11 6)) (.test 11 1 (.move 32 11 6) (.test 11 2 (.move 32 11 6) (.move 3872 11 5)))))))))))))))]

theorem checked23_5_6 : Covered 23 family23 5 6 :=
  run_ok (ts := rules23_5_6) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked23_5_6
