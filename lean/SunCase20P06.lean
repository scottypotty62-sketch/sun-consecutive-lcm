import SunFamily20

/-! # All cases at the anchor site 6 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x6L := (start family20.fields).map (refineCell 2 4 false)

private def t6L : Tree := .keep

private theorem h6L : Pass 6 x6L :=
  ⟨t6L, by decide +kernel⟩
private def x6R := (start family20.fields).map (refineCell 2 4 true)
private def x6RL := x6R.map (refineCell 2 5 false)

private def t6RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 (.move 1 6 8) (.move 4 9 7))))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 3 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 9 7)) (.test 7 2 (.test 11 1 (.move 1 6 8) (.move 4 9 7)) (.move 2 7 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 3 9 7)) (.test 7 2 (.test 11 1 (.move 1 6 8) (.move 2 9 7)) (.move 2 7 7))) (.move 2 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.test 5 2 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.move 2 7 7))) (.test 5 1 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.test 5 2 (.test 7 1 (.move 3 8 7) (.test 7 2 (.move 3 8 7) (.move 2 7 7))) (.move 2 7 7)))))))

private theorem h6RL : Pass 6 x6RL :=
  ⟨t6RL, by decide +kernel⟩
private def x6RR := x6R.map (refineCell 2 5 true)
private def x6RRL := x6RR.map (refineCell 2 6 false)

private def t6RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 8 7) (.test 7 2 (.move 2 8 7) (.move 3 8 7))) (.test 5 2 (.test 7 1 (.move 2 8 7) (.test 7 2 (.move 2 8 7) (.move 3 8 7))) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 8 7) (.test 7 2 (.move 2 8 7) (.move 6 9 6))) (.test 5 2 (.test 7 1 (.move 2 8 7) (.test 7 2 (.move 2 8 7) (.move 4 9 7))) (.test 7 1 (.test 11 1 (.move 2 8 7) (.move 4 9 7)) (.move 4 9 7)))) (.test 5 1 (.test 7 1 (.move 2 8 7) (.test 7 2 (.move 2 8 7) (.move 6 9 6))) (.test 5 2 (.test 7 1 (.move 2 8 7) (.test 7 2 (.move 2 8 7) (.move 4 9 7))) (.test 7 1 (.move 9 9 6) (.move 4 9 7))))))))

private theorem h6RRL : Pass 6 x6RRL :=
  ⟨t6RRL, by decide +kernel⟩
private def x6RRR := x6RR.map (refineCell 2 6 true)
private def x6RRRL := x6RRR.map (refineCell 2 7 false)

private def t6RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

private theorem h6RRRL : Pass 6 x6RRRL :=
  ⟨t6RRRL, by decide +kernel⟩
private def x6RRRR := x6RRR.map (refineCell 2 7 true)
private def x6RRRRL := x6RRRR.map (refineCell 2 8 false)

private def t6RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

private theorem h6RRRRL : Pass 6 x6RRRRL :=
  ⟨t6RRRRL, by decide +kernel⟩
private def x6RRRRR := x6RRRR.map (refineCell 2 8 true)
private def x6RRRRRL := x6RRRRR.map (refineCell 2 9 false)

private def t6RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

private theorem h6RRRRRL : Pass 6 x6RRRRRL :=
  ⟨t6RRRRRL, by decide +kernel⟩
private def x6RRRRRR := x6RRRRR.map (refineCell 2 9 true)
private def x6RRRRRRL := x6RRRRRR.map (refineCell 2 10 false)

private def t6RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

private theorem h6RRRRRRL : Pass 6 x6RRRRRRL :=
  ⟨t6RRRRRRL, by decide +kernel⟩
private def x6RRRRRRR := x6RRRRRR.map (refineCell 2 10 true)
private def x6RRRRRRRL := x6RRRRRRR.map (refineCell 2 11 false)

private def t6RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h6RRRRRRRL : Pass 6 x6RRRRRRRL :=
  ⟨t6RRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRR := x6RRRRRRR.map (refineCell 2 11 true)
private def x6RRRRRRRRL := x6RRRRRRRR.map (refineCell 2 12 false)

private def t6RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h6RRRRRRRRL : Pass 6 x6RRRRRRRRL :=
  ⟨t6RRRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRRR := x6RRRRRRRR.map (refineCell 2 12 true)

private def t6RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 8 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 6 8)) (.move 1 6 8)) (.test 5 2 (.move 1 6 8) (.move 2 8 7))) (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))))))

private theorem h6RRRRRRRRR : Pass 6 x6RRRRRRRRR :=
  ⟨t6RRRRRRRRR, by decide +kernel⟩

theorem checked20_6 : Covered 20 family20 6 7 :=
  sole (branch 2 4 h6L (branch 2 5 h6RL (branch 2 6 h6RRL (branch 2 7 h6RRRL (branch 2 8 h6RRRRL (branch 2 9 h6RRRRRL (branch 2 10 h6RRRRRRL (branch 2 11 h6RRRRRRRL (branch 2 12 h6RRRRRRRRL h6RRRRRRRRR)))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_6
