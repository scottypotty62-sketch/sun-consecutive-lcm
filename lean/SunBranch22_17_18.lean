import SunFamily22

/-! # Check the anchor positions from 17 to 17 at length 22 -/
namespace SunAdjust22
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules22_17_18 : List Tree := [
  (.test 2 4 (.test 3 2 .keep (.test 3 3 .keep (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 11 8))))))) (.test 2 5 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 7 11 8))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 7 12 8))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 11 3 (.test 13 1 .keep (.move 2 14 8)) (.move 11 11 8)))) (.move 5 12 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 2 14 8)) (.move 2 14 8)) (.test 5 1 (.test 7 1 (.move 3 13 8) (.move 2 14 8)) (.move 2 14 8)))) (.test 2 6 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 7 11 8))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 8))) (.test 7 1 (.move 2 14 8) (.move 5 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 8 11 8)) (.move 8 11 8)))) (.test 2 7 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 4 12 8))))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.test 7 1 (.move 2 14 8) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 14 8) (.move 8 11 8)) (.move 16 11 7))))) (.test 2 8 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 4 12 8))))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.test 7 1 (.move 2 14 8) (.move 4 12 8)))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.test 5 2 (.test 7 1 (.move 2 14 8) (.move 14 11 7)) (.move 16 11 7))))) (.test 2 9 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.test 11 1 (.move 16 11 7) (.move 88 11 6)) (.test 7 2 (.test 11 1 (.move 14 11 7) (.move 77 11 6)) (.move 32 11 6))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 16 11 7))) (.test 5 2 (.test 7 1 .keep (.move 4 12 8)) (.move 16 11 7))) (.test 3 3 (.move 6 11 8) (.test 5 1 (.move 16 11 7) (.test 5 2 (.move 16 11 7) (.test 7 1 (.move 32 11 6) (.test 7 2 (.move 32 11 6) (.test 11 1 (.move 128 11 6) (.test 11 2 (.move 128 11 6) (.test 11 3 (.move 132 11 6) (.test 11 4 (.move 484 11 6) (.move 3872 11 4)))))))))))))))))]

theorem checked22_17_18 : Covered 22 family22 17 18 :=
  run_ok (ts := rules22_17_18) (by decide +kernel)
end SunAdjust22
#print axioms SunAdjust22.checked22_17_18
