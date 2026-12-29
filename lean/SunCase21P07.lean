import SunFamily21

/-! # All cases at the anchor site 7 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x7L := (start family21.fields).map (refineCell 2 4 false)

private def t7L : Tree := .keep

private theorem h7L : Pass 7 x7L :=
  ⟨t7L, by decide +kernel⟩
private def x7R := (start family21.fields).map (refineCell 2 4 true)
private def x7RL := x7R.map (refineCell 2 5 false)

private def t7RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 10 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 3 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 7)) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 4 9 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 9 7) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 4 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 5 10 7) (.move 4 9 7)))))))

private theorem h7RL : Pass 7 x7RL :=
  ⟨t7RL, by decide +kernel⟩
private def x7RR := x7R.map (refineCell 2 5 true)
private def x7RRL := x7RR.map (refineCell 2 6 false)

private def t7RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 9 7) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 8 10 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 8 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 8 10 7)))))))

private theorem h7RRL : Pass 7 x7RRL :=
  ⟨t7RRL, by decide +kernel⟩
private def x7RRR := x7RR.map (refineCell 2 6 true)
private def x7RRRL := x7RRR.map (refineCell 2 7 false)

private def t7RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 8 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 8 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 8 10 7)))))))

private theorem h7RRRL : Pass 7 x7RRRL :=
  ⟨t7RRRL, by decide +kernel⟩
private def x7RRRR := x7RRR.map (refineCell 2 7 true)
private def x7RRRRL := x7RRRR.map (refineCell 2 8 false)

private def t7RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 8 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 32 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 32 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 32 10 7)))))))

private theorem h7RRRRL : Pass 7 x7RRRRL :=
  ⟨t7RRRRL, by decide +kernel⟩
private def x7RRRRR := x7RRRR.map (refineCell 2 8 true)
private def x7RRRRRL := x7RRRRR.map (refineCell 2 9 false)

private def t7RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 8 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 32 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 32 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 32 10 7)))))))

private theorem h7RRRRRL : Pass 7 x7RRRRRL :=
  ⟨t7RRRRRL, by decide +kernel⟩
private def x7RRRRRR := x7RRRRR.map (refineCell 2 9 true)
private def x7RRRRRRL := x7RRRRRR.map (refineCell 2 10 false)

private def t7RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h7RRRRRRL : Pass 7 x7RRRRRRL :=
  ⟨t7RRRRRRL, by decide +kernel⟩
private def x7RRRRRRR := x7RRRRRR.map (refineCell 2 10 true)
private def x7RRRRRRRL := x7RRRRRRR.map (refineCell 2 11 false)

private def t7RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h7RRRRRRRL : Pass 7 x7RRRRRRRL :=
  ⟨t7RRRRRRRL, by decide +kernel⟩
private def x7RRRRRRRR := x7RRRRRRR.map (refineCell 2 11 true)
private def x7RRRRRRRRL := x7RRRRRRRR.map (refineCell 2 12 false)

private def t7RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h7RRRRRRRRL : Pass 7 x7RRRRRRRRL :=
  ⟨t7RRRRRRRRL, by decide +kernel⟩
private def x7RRRRRRRRR := x7RRRRRRRR.map (refineCell 2 12 true)

private def t7RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 7 8)) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 1 7 8)) (.move 1 7 8)) (.move 1 7 8))) (.test 5 2 (.move 1 7 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 9 10 7))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

private theorem h7RRRRRRRRR : Pass 7 x7RRRRRRRRR :=
  ⟨t7RRRRRRRRR, by decide +kernel⟩

theorem checked21_7 : Covered 21 family21 7 8 :=
  sole (branch 2 4 h7L (branch 2 5 h7RL (branch 2 6 h7RRL (branch 2 7 h7RRRL (branch 2 8 h7RRRRL (branch 2 9 h7RRRRRL (branch 2 10 h7RRRRRRL (branch 2 11 h7RRRRRRRL (branch 2 12 h7RRRRRRRRL h7RRRRRRRRR)))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_7
