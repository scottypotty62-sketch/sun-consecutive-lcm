import SunFamily21

/-! # All cases at the anchor site 5 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x5L := (start family21.fields).map (refineCell 2 4 false)

private def t5L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 9 9 7))))))))

private theorem h5L : Pass 5 x5L :=
  ⟨t5L, by decide +kernel⟩
private def x5R := (start family21.fields).map (refineCell 2 4 true)
private def x5RL := x5R.map (refineCell 2 5 false)

private def t5RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 9 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 3 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 11 10 7)) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 2 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 8 7) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 2 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 5 10 7) (.move 2 7 7)))))))

private theorem h5RL : Pass 5 x5RL :=
  ⟨t5RL, by decide +kernel⟩
private def x5RR := x5R.map (refineCell 2 5 true)
private def x5RRL := x5RR.map (refineCell 2 6 false)

private def t5RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 9 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 8 7) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 8 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 8 9 7)))))))

private theorem h5RRL : Pass 5 x5RRL :=
  ⟨t5RRL, by decide +kernel⟩
private def x5RRR := x5RR.map (refineCell 2 6 true)
private def x5RRRL := x5RRR.map (refineCell 2 7 false)

private def t5RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 9 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 8 7) (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 8 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 8 10 7)))))))

private theorem h5RRRL : Pass 5 x5RRRL :=
  ⟨t5RRRL, by decide +kernel⟩
private def x5RRRR := x5RRR.map (refineCell 2 7 true)
private def x5RRRRL := x5RRRR.map (refineCell 2 8 false)

private def t5RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 8 9 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 32 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 32 10 7)))))))

private theorem h5RRRRL : Pass 5 x5RRRRL :=
  ⟨t5RRRRL, by decide +kernel⟩
private def x5RRRRR := x5RRRR.map (refineCell 2 8 true)
private def x5RRRRRL := x5RRRRR.map (refineCell 2 9 false)

private def t5RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 8 9 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 32 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 32 10 7)))))))

private theorem h5RRRRRL : Pass 5 x5RRRRRL :=
  ⟨t5RRRRRL, by decide +kernel⟩
private def x5RRRRRR := x5RRRRR.map (refineCell 2 9 true)
private def x5RRRRRRL := x5RRRRRR.map (refineCell 2 10 false)

private def t5RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h5RRRRRRL : Pass 5 x5RRRRRRL :=
  ⟨t5RRRRRRL, by decide +kernel⟩
private def x5RRRRRRR := x5RRRRRR.map (refineCell 2 10 true)
private def x5RRRRRRRL := x5RRRRRRR.map (refineCell 2 11 false)

private def t5RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h5RRRRRRRL : Pass 5 x5RRRRRRRL :=
  ⟨t5RRRRRRRL, by decide +kernel⟩
private def x5RRRRRRRR := x5RRRRRRR.map (refineCell 2 11 true)

private def t5RRRRRRRR : Tree := (.test 2 12 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move 32 10 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 5 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.move 9 9 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 5 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5)))))))))))))

private theorem h5RRRRRRRR : Pass 5 x5RRRRRRRR :=
  ⟨t5RRRRRRRR, by decide +kernel⟩

theorem checked21_5 : Covered 21 family21 5 6 :=
  sole (branch 2 4 h5L (branch 2 5 h5RL (branch 2 6 h5RRL (branch 2 7 h5RRRL (branch 2 8 h5RRRRL (branch 2 9 h5RRRRRL (branch 2 10 h5RRRRRRL (branch 2 11 h5RRRRRRRL h5RRRRRRRR))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_5
