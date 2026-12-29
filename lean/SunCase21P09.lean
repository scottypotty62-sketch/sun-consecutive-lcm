import SunFamily21

/-! # All cases at the anchor site 9 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x9L := (start family21.fields).map (refineCell 2 4 false)

private def t9L : Tree := .keep

private theorem h9L : Pass 9 x9L :=
  ⟨t9L, by decide +kernel⟩
private def x9R := (start family21.fields).map (refineCell 2 4 true)
private def x9RL := x9R.map (refineCell 2 5 false)

private def t9RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 4 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 4 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 4 10 7)))))))

private theorem h9RL : Pass 9 x9RL :=
  ⟨t9RL, by decide +kernel⟩
private def x9RR := x9R.map (refineCell 2 5 true)
private def x9RRL := x9RR.map (refineCell 2 6 false)

private def t9RRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7)))))))

private theorem h9RRL : Pass 9 x9RRL :=
  ⟨t9RRL, by decide +kernel⟩
private def x9RRR := x9RR.map (refineCell 2 6 true)
private def x9RRRL := x9RRR.map (refineCell 2 7 false)

private def t9RRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7)))))))

private theorem h9RRRL : Pass 9 x9RRRL :=
  ⟨t9RRRL, by decide +kernel⟩
private def x9RRRR := x9RRR.map (refineCell 2 7 true)
private def x9RRRRL := x9RRRR.map (refineCell 2 8 false)

private def t9RRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7)))))))

private theorem h9RRRRL : Pass 9 x9RRRRL :=
  ⟨t9RRRRL, by decide +kernel⟩
private def x9RRRRR := x9RRRR.map (refineCell 2 8 true)
private def x9RRRRRL := x9RRRRR.map (refineCell 2 9 false)

private def t9RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7)))))))

private theorem h9RRRRRL : Pass 9 x9RRRRRL :=
  ⟨t9RRRRRL, by decide +kernel⟩
private def x9RRRRRR := x9RRRRR.map (refineCell 2 9 true)
private def x9RRRRRRL := x9RRRRRR.map (refineCell 2 10 false)

private def t9RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h9RRRRRRL : Pass 9 x9RRRRRRL :=
  ⟨t9RRRRRRL, by decide +kernel⟩
private def x9RRRRRRR := x9RRRRRR.map (refineCell 2 10 true)

private def t9RRRRRRR : Tree := (.test 2 11 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6))))))))) (.test 2 12 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 13 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))))

private theorem h9RRRRRRR : Pass 9 x9RRRRRRR :=
  ⟨t9RRRRRRR, by decide +kernel⟩

theorem checked21_9 : Covered 21 family21 9 10 :=
  sole (branch 2 4 h9L (branch 2 5 h9RL (branch 2 6 h9RRL (branch 2 7 h9RRRL (branch 2 8 h9RRRRL (branch 2 9 h9RRRRRL (branch 2 10 h9RRRRRRL h9RRRRRRR)))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_9
