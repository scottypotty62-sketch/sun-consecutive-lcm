import SunFamily32

/-! # Check the anchor positions from 0 to 31 at length 32 -/
namespace SunAdjust
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000

def rules32_0_32 : List Tree := [
  (.test 2 5 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 3 10 10))))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))) (.test 19 1 (.test 23 1 .keep (.move 2 9 10)) (.test 23 1 (.test 29 1 .keep (.move 2 8 10)) (.move 2 9 10)))))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10)))))) (.test 11 1 (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))) (.test 19 1 (.test 23 1 .keep (.move 2 9 10)) (.test 23 1 (.test 29 1 .keep (.move 2 8 10)) (.move 2 9 10))))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))) (.test 19 1 (.test 23 1 .keep (.move 2 9 10)) (.test 23 1 (.test 29 1 .keep (.move 2 8 10)) (.move 2 9 10)))) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 2 9 10)) (.test 23 1 (.test 29 1 .keep (.move 2 8 10)) (.move 2 9 10))) (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 8 10)) (.move 2 9 10)) (.test 23 1 (.test 29 1 (.test 31 1 .keep (.move 2 8 10)) (.move 2 8 10)) (.move 2 9 10))))))) (.move 3 11 10)))),
  (.test 2 5 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10)))))))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))))) (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10)))) (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))) (.test 19 1 (.test 23 1 .keep (.move 2 9 10)) (.test 23 1 (.test 29 1 .keep (.move 2 8 10)) (.move 2 9 10))))))) (.move 3 11 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))) (.test 19 1 (.test 23 1 .keep (.move 2 9 10)) (.test 23 1 (.test 29 1 .keep (.move 2 9 10)) (.move 2 9 10))))))) (.move 3 11 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 9 10))))))) (.move 3 11 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 3 12 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 3 12 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 3 12 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 12 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 12 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 12 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 13 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 13 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 14 10)))),
  .keep,
  .keep,
  .keep,
  .keep,
  .keep,
  .keep,
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 17 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 18 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 18 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 19 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 19 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 2 19 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 3 19 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 3 19 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 .keep (.move 3 19 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))))))) (.move 3 20 10)))),
  (.test 2 5 .keep (.test 3 3 .keep (.test 5 2 (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))) (.test 19 1 (.test 23 1 .keep (.move 2 22 10)) (.test 23 1 (.test 29 1 .keep (.move 2 22 10)) (.move 2 22 10))))))) (.move 3 20 10)))),
  (.test 2 5 .keep (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10)))))))) (.test 5 2 (.test 7 1 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))))) (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10)))) (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))) (.test 19 1 (.test 23 1 .keep (.move 2 22 10)) (.test 23 1 (.test 29 1 .keep (.move 2 23 10)) (.move 2 22 10))))))) (.move 3 20 10)))),
  (.test 2 5 (.test 3 3 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 3 21 10))))))))) (.test 3 3 (.test 5 2 .keep (.test 7 1 .keep (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))) (.test 19 1 (.test 23 1 .keep (.move 2 22 10)) (.test 23 1 (.test 29 1 .keep (.move 2 23 10)) (.move 2 22 10)))))))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.test 13 1 .keep (.test 17 1 .keep (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10)))))) (.test 11 1 (.test 13 1 .keep (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))) (.test 19 1 (.test 23 1 .keep (.move 2 22 10)) (.test 23 1 (.test 29 1 .keep (.move 2 23 10)) (.move 2 22 10))))) (.test 13 1 (.test 17 1 (.test 19 1 .keep (.test 23 1 .keep (.move 2 22 10))) (.test 19 1 (.test 23 1 .keep (.move 2 22 10)) (.test 23 1 (.test 29 1 .keep (.move 2 23 10)) (.move 2 22 10)))) (.test 17 1 (.test 19 1 (.test 23 1 .keep (.move 2 22 10)) (.test 23 1 (.test 29 1 .keep (.move 2 23 10)) (.move 2 22 10))) (.test 19 1 (.test 23 1 (.test 29 1 .keep (.move 2 23 10)) (.move 2 22 10)) (.test 23 1 (.test 29 1 (.test 31 1 .keep (.move 2 23 10)) (.move 2 23 10)) (.move 2 22 10))))))) (.move 3 20 10))))]

theorem checked32_0_32 : Covered 32 family32 0 32 :=
  run_ok (ts := rules32_0_32) (by decide +kernel)
end SunAdjust
#print axioms SunAdjust.checked32_0_32
