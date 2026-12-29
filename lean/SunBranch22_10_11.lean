import SunFamily22

/-! # Check the anchor positions from 10 to 10 at length 22 -/
namespace SunAdjust22
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules22_10_11 : List Tree := [
  (.test 2 4 .keep (.test 2 5 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 4 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 4 10 8)) (.move 4 10 8)))) (.test 2 6 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 8 10 8)) (.test 11 1 .keep (.move 7 10 8)))) (.test 7 1 .keep (.move 2 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 8 10 8)) (.move 8 10 8)))) (.test 2 7 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 2 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 10 8) (.move 8 10 8)) (.move 16 10 7))))) (.test 2 8 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.test 11 1 .keep (.move 4 10 8)))) (.test 7 1 .keep (.move 2 10 8)))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.test 7 1 .keep (.move 14 10 7)) (.test 5 2 (.test 7 1 (.move 2 10 8) (.move 14 10 7)) (.move 16 10 7))))) (.test 2 9 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.move 16 9 7))) (.move 16 10 7))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.test 11 1 (.move 16 10 7) (.move 88 10 6)) (.test 7 2 (.test 11 1 (.move 14 10 7) (.move 77 10 6)) (.move 32 10 6))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 4 10 8)) (.move 16 9 7))) (.move 16 10 7))) (.test 3 3 (.move 3 10 8) (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 16 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.test 11 1 (.move 128 10 6) (.test 11 2 (.move 128 10 6) (.test 11 3 (.move 132 10 6) (.test 11 4 (.move 484 10 6) (.move 3872 10 4)))))))))))))))))]

theorem checked22_10_11 : Covered 22 family22 10 11 :=
  run_ok (ts := rules22_10_11) (by decide +kernel)
end SunAdjust22
#print axioms SunAdjust22.checked22_10_11
