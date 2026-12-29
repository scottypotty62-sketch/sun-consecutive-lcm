import SunFamily20

/-! # All cases at the anchor site 14 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x14L := (start family20.fields).map (refineCell 2 4 false)

private def t14L : Tree := .keep

private theorem h14L : Pass 14 x14L :=
  ⟨t14L, by decide +kernel⟩
private def x14R := (start family20.fields).map (refineCell 2 4 true)
private def x14RL := x14R.map (refineCell 2 5 false)

private def t14RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 2 12 7)) (.move 2 12 7)))))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 7)) (.test 7 2 (.test 11 1 .keep (.move 4 10 7)) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 4 10 7)) (.test 7 2 (.test 11 1 .keep (.move 3 10 7)) (.move 2 12 7))) (.move 2 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.move 2 12 7))) (.test 5 1 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.move 2 12 7)))))))

private theorem h14RL : Pass 14 x14RL :=
  ⟨t14RL, by decide +kernel⟩
private def x14RR := x14R.map (refineCell 2 5 true)
private def x14RRL := x14RR.map (refineCell 2 6 false)

private def t14RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 3 11 7))) (.test 5 2 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 3 11 7))) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 6 10 6))) (.test 5 2 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 4 10 7))) (.test 7 1 (.test 11 1 (.move 2 12 7) (.move 4 10 7)) (.move 4 10 7)))) (.test 5 1 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 6 10 6))) (.test 5 2 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 4 10 7))) (.test 7 1 (.move 9 10 6) (.move 4 10 7))))))))

private theorem h14RRL : Pass 14 x14RRL :=
  ⟨t14RRL, by decide +kernel⟩
private def x14RRR := x14RR.map (refineCell 2 6 true)
private def x14RRRL := x14RRR.map (refineCell 2 7 false)

private def t14RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 12 10 6) (.test 7 2 (.move 12 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 9 10 6) (.test 7 2 (.move 9 10 6) (.move 32 10 6)))))))))

private theorem h14RRRL : Pass 14 x14RRRL :=
  ⟨t14RRRL, by decide +kernel⟩
private def x14RRRR := x14RRR.map (refineCell 2 7 true)
private def x14RRRRL := x14RRRR.map (refineCell 2 8 false)

private def t14RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h14RRRRL : Pass 14 x14RRRRL :=
  ⟨t14RRRRL, by decide +kernel⟩
private def x14RRRRR := x14RRRR.map (refineCell 2 8 true)
private def x14RRRRRL := x14RRRRR.map (refineCell 2 9 false)

private def t14RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h14RRRRRL : Pass 14 x14RRRRRL :=
  ⟨t14RRRRRL, by decide +kernel⟩
private def x14RRRRRR := x14RRRRR.map (refineCell 2 9 true)
private def x14RRRRRRL := x14RRRRRR.map (refineCell 2 10 false)

private def t14RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 64 10 6)))))))))

private theorem h14RRRRRRL : Pass 14 x14RRRRRRL :=
  ⟨t14RRRRRRL, by decide +kernel⟩
private def x14RRRRRRR := x14RRRRRR.map (refineCell 2 10 true)
private def x14RRRRRRRL := x14RRRRRRR.map (refineCell 2 11 false)

private def t14RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h14RRRRRRRL : Pass 14 x14RRRRRRRL :=
  ⟨t14RRRRRRRL, by decide +kernel⟩
private def x14RRRRRRRR := x14RRRRRRR.map (refineCell 2 11 true)
private def x14RRRRRRRRL := x14RRRRRRRR.map (refineCell 2 12 false)

private def t14RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h14RRRRRRRRL : Pass 14 x14RRRRRRRRL :=
  ⟨t14RRRRRRRRL, by decide +kernel⟩
private def x14RRRRRRRRR := x14RRRRRRRR.map (refineCell 2 12 true)

private def t14RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.move 1 14 8) (.test 5 2 (.move 1 14 8) (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))))))

private theorem h14RRRRRRRRR : Pass 14 x14RRRRRRRRR :=
  ⟨t14RRRRRRRRR, by decide +kernel⟩

theorem checked20_14 : Covered 20 family20 14 15 :=
  sole (branch 2 4 h14L (branch 2 5 h14RL (branch 2 6 h14RRL (branch 2 7 h14RRRL (branch 2 8 h14RRRRL (branch 2 9 h14RRRRRL (branch 2 10 h14RRRRRRL (branch 2 11 h14RRRRRRRL (branch 2 12 h14RRRRRRRRL h14RRRRRRRRR)))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_14
