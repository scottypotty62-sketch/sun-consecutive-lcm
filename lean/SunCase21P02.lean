import SunFamily21

/-! # All cases at the anchor site 2 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x2L := (start family21.fields).map (refineCell 2 4 false)

private def t2L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 5 8 7)))) (.test 7 2 (.test 11 1 .keep (.move 11 9 7)) (.move 7 9 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))) (.test 7 2 (.test 11 1 .keep (.move 11 9 7)) (.move 7 9 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))) (.move 9 9 7))))))))

private theorem h2L : Pass 2 x2L :=
  ⟨t2L, by decide +kernel⟩
private def x2R := (start family21.fields).map (refineCell 2 4 true)
private def x2RL := x2R.map (refineCell 2 5 false)

private def t2RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 9 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 9 7)) (.test 11 2 (.test 13 1 .keep (.move 4 9 7)) (.move 2 6 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 9 10 7))) (.test 5 2 (.test 7 1 .keep (.move 1 2 8)) (.move 9 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 3 8 7)) (.move 11 9 7)) (.test 7 2 (.move 7 9 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 5 8 7) (.move 1 2 8)) (.move 2 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 6 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 6 7)))))))

private theorem h2RL : Pass 2 x2RL :=
  ⟨t2RL, by decide +kernel⟩
private def x2RR := x2R.map (refineCell 2 5 true)
private def x2RRL := x2RR.map (refineCell 2 6 false)

private def t2RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 9 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 2 6 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 6 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 6 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 6 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 7 7)))))))

private theorem h2RRL : Pass 2 x2RRL :=
  ⟨t2RRL, by decide +kernel⟩
private def x2RRR := x2RR.map (refineCell 2 6 true)
private def x2RRRL := x2RRR.map (refineCell 2 7 false)

private def t2RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 6 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 10 7)))))))

private theorem h2RRRL : Pass 2 x2RRRL :=
  ⟨t2RRRL, by decide +kernel⟩
private def x2RRRR := x2RRR.map (refineCell 2 7 true)
private def x2RRRRL := x2RRRR.map (refineCell 2 8 false)

private def t2RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h2RRRRL : Pass 2 x2RRRRL :=
  ⟨t2RRRRL, by decide +kernel⟩
private def x2RRRRR := x2RRRR.map (refineCell 2 8 true)
private def x2RRRRRL := x2RRRRR.map (refineCell 2 9 false)

private def t2RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h2RRRRRL : Pass 2 x2RRRRRL :=
  ⟨t2RRRRRL, by decide +kernel⟩
private def x2RRRRRR := x2RRRRR.map (refineCell 2 9 true)
private def x2RRRRRRL := x2RRRRRR.map (refineCell 2 10 false)

private def t2RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h2RRRRRRL : Pass 2 x2RRRRRRL :=
  ⟨t2RRRRRRL, by decide +kernel⟩
private def x2RRRRRRR := x2RRRRRR.map (refineCell 2 10 true)
private def x2RRRRRRRL := x2RRRRRRR.map (refineCell 2 11 false)

private def t2RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h2RRRRRRRL : Pass 2 x2RRRRRRRL :=
  ⟨t2RRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRR := x2RRRRRRR.map (refineCell 2 11 true)
private def x2RRRRRRRRL := x2RRRRRRRR.map (refineCell 2 12 false)

private def t2RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h2RRRRRRRRL : Pass 2 x2RRRRRRRRL :=
  ⟨t2RRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRR := x2RRRRRRRR.map (refineCell 2 12 true)

private def t2RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.move 4 8 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

private theorem h2RRRRRRRRR : Pass 2 x2RRRRRRRRR :=
  ⟨t2RRRRRRRRR, by decide +kernel⟩

theorem checked21_2 : Covered 21 family21 2 3 :=
  sole (branch 2 4 h2L (branch 2 5 h2RL (branch 2 6 h2RRL (branch 2 7 h2RRRL (branch 2 8 h2RRRRL (branch 2 9 h2RRRRRL (branch 2 10 h2RRRRRRL (branch 2 11 h2RRRRRRRL (branch 2 12 h2RRRRRRRRL h2RRRRRRRRR)))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_2
