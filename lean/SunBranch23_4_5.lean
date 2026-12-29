import SunFamily23

/-! # Check the anchor positions from 4 to 4 at length 23 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules23_4_5 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 10 7))))))) (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 5 9 7))) (.test 7 2 (.test 11 1 .keep (.move 2 7 8)) (.move 2 7 8))))) (.test 3 3 (.test 5 1 .keep (.move 2 7 8)) (.test 5 1 (.test 7 1 (.move 3 8 8) (.move 2 7 8)) (.move 2 7 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.test 7 2 (.test 11 1 .keep (.move 2 8 8)) (.move 5 9 7))))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 4 9 8)) (.test 7 1 (.test 11 1 (.move 5 11 7) (.move 4 9 8)) (.move 4 9 8)))))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 4 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 5 11 7) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 5 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 4 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 5 11 7) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 5 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 4 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 5 11 7) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 5 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.move 2 8 8)) (.move 4 9 8)))) (.test 3 3 (.test 5 1 .keep (.move 3 9 8)) (.test 5 1 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 2 8 8) (.move 7 10 7)) (.test 7 1 (.test 11 1 (.move 5 11 7) (.move 88 11 7)) (.test 7 2 (.test 11 1 (.move 5 11 7) (.move 77 11 6)) (.test 11 1 (.move 32 11 6) (.test 11 2 (.move 32 11 6) (.move 3872 11 5)))))))))))))))]

theorem checked23_4_5 : Covered 23 family23 4 5 :=
  run_ok (ts := rules23_4_5) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked23_4_5
