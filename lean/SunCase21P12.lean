import SunFamily21

/-! # All cases at the anchor site 12 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x12L := (start family21.fields).map (refineCell 2 4 false)

private def t12L : Tree := .keep

private theorem h12L : Pass 12 x12L :=
  ⟨t12L, by decide +kernel⟩
private def x12R := (start family21.fields).map (refineCell 2 4 true)
private def x12RL := x12R.map (refineCell 2 5 false)

private def t12RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.test 7 1 .keep (.move 7 10 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 4 11 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 4 11 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 4 11 7)))))))

private theorem h12RL : Pass 12 x12RL :=
  ⟨t12RL, by decide +kernel⟩
private def x12RR := x12R.map (refineCell 2 5 true)
private def x12RRL := x12RR.map (refineCell 2 6 false)

private def t12RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7)))))))

private theorem h12RRL : Pass 12 x12RRL :=
  ⟨t12RRL, by decide +kernel⟩
private def x12RRR := x12RR.map (refineCell 2 6 true)
private def x12RRRL := x12RRR.map (refineCell 2 7 false)

private def t12RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7)))))))

private theorem h12RRRL : Pass 12 x12RRRL :=
  ⟨t12RRRL, by decide +kernel⟩
private def x12RRRR := x12RRR.map (refineCell 2 7 true)
private def x12RRRRL := x12RRRR.map (refineCell 2 8 false)

private def t12RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 8 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7)))))))

private theorem h12RRRRL : Pass 12 x12RRRRL :=
  ⟨t12RRRRL, by decide +kernel⟩
private def x12RRRRR := x12RRRR.map (refineCell 2 8 true)
private def x12RRRRRL := x12RRRRR.map (refineCell 2 9 false)

private def t12RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 8 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7)))))))

private theorem h12RRRRRL : Pass 12 x12RRRRRL :=
  ⟨t12RRRRRL, by decide +kernel⟩
private def x12RRRRRR := x12RRRRR.map (refineCell 2 9 true)
private def x12RRRRRRL := x12RRRRRR.map (refineCell 2 10 false)

private def t12RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h12RRRRRRL : Pass 12 x12RRRRRRL :=
  ⟨t12RRRRRRL, by decide +kernel⟩
private def x12RRRRRRR := x12RRRRRR.map (refineCell 2 10 true)
private def x12RRRRRRRL := x12RRRRRRR.map (refineCell 2 11 false)

private def t12RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h12RRRRRRRL : Pass 12 x12RRRRRRRL :=
  ⟨t12RRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRR := x12RRRRRRR.map (refineCell 2 11 true)
private def x12RRRRRRRRL := x12RRRRRRRR.map (refineCell 2 12 false)

private def t12RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h12RRRRRRRRL : Pass 12 x12RRRRRRRRL :=
  ⟨t12RRRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRRR := x12RRRRRRRR.map (refineCell 2 12 true)

private def t12RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move 5 10 7)) (.move 5 10 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move 1 12 8)) (.test 5 2 (.move 1 12 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

private theorem h12RRRRRRRRR : Pass 12 x12RRRRRRRRR :=
  ⟨t12RRRRRRRRR, by decide +kernel⟩

theorem checked21_12 : Covered 21 family21 12 13 :=
  sole (branch 2 4 h12L (branch 2 5 h12RL (branch 2 6 h12RRL (branch 2 7 h12RRRL (branch 2 8 h12RRRRL (branch 2 9 h12RRRRRL (branch 2 10 h12RRRRRRL (branch 2 11 h12RRRRRRRL (branch 2 12 h12RRRRRRRRL h12RRRRRRRRR)))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_12
