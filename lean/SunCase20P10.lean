import SunFamily20

/-! # All cases at the anchor site 10 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x10L := (start family20.fields).map (refineCell 2 4 false)

private def t10L : Tree := .keep

private theorem h10L : Pass 10 x10L :=
  ⟨t10L, by decide +kernel⟩
private def x10R := (start family20.fields).map (refineCell 2 4 true)
private def x10RL := x10R.map (refineCell 2 5 false)

private def t10RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 10 8) (.move 3 11 7))) (.test 5 2 (.test 7 1 (.move 1 10 8) (.test 7 2 (.move 1 10 8) (.move 2 10 7))) (.move 4 10 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 10 8) (.move 4 10 7))) (.test 5 2 (.test 7 1 (.move 1 10 8) (.test 7 2 (.move 1 10 8) (.move 2 10 7))) (.move 4 10 7))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 10 8) (.move 4 10 7))) (.test 5 2 (.test 7 1 (.move 1 10 8) (.test 7 2 (.move 1 10 8) (.move 2 10 7))) (.move 4 10 7)))))))

private theorem h10RL : Pass 10 x10RL :=
  ⟨t10RL, by decide +kernel⟩
private def x10RR := x10R.map (refineCell 2 5 true)
private def x10RRL := x10RR.map (refineCell 2 6 false)

private def t10RRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 10 8) (.move 3 11 7))) (.test 5 2 (.test 7 1 (.move 1 10 8) (.test 7 2 (.move 1 10 8) (.move 3 10 7))) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 10 8) (.move 6 10 6))) (.test 5 2 (.test 7 1 (.move 1 10 8) (.test 7 2 (.move 1 10 8) (.move 4 10 7))) (.test 7 1 (.test 11 1 (.move 6 11 6) (.move 4 10 7)) (.move 4 10 7)))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 10 8) (.move 6 10 6))) (.test 5 2 (.test 7 1 (.move 1 10 8) (.test 7 2 (.move 1 10 8) (.move 4 10 7))) (.test 7 1 (.move 9 10 6) (.move 4 10 7))))))))

private theorem h10RRL : Pass 10 x10RRL :=
  ⟨t10RRL, by decide +kernel⟩
private def x10RRR := x10RR.map (refineCell 2 6 true)
private def x10RRRL := x10RRR.map (refineCell 2 7 false)

private def t10RRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 12 10 6) (.test 7 2 (.move 12 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 9 10 6) (.test 7 2 (.move 9 10 6) (.move 32 10 6)))))))))

private theorem h10RRRL : Pass 10 x10RRRL :=
  ⟨t10RRRL, by decide +kernel⟩
private def x10RRRR := x10RRR.map (refineCell 2 7 true)
private def x10RRRRL := x10RRRR.map (refineCell 2 8 false)

private def t10RRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h10RRRRL : Pass 10 x10RRRRL :=
  ⟨t10RRRRL, by decide +kernel⟩
private def x10RRRRR := x10RRRR.map (refineCell 2 8 true)
private def x10RRRRRL := x10RRRRR.map (refineCell 2 9 false)

private def t10RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h10RRRRRL : Pass 10 x10RRRRRL :=
  ⟨t10RRRRRL, by decide +kernel⟩
private def x10RRRRRR := x10RRRRR.map (refineCell 2 9 true)
private def x10RRRRRRL := x10RRRRRR.map (refineCell 2 10 false)

private def t10RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 64 10 6)))))))))

private theorem h10RRRRRRL : Pass 10 x10RRRRRRL :=
  ⟨t10RRRRRRL, by decide +kernel⟩
private def x10RRRRRRR := x10RRRRRR.map (refineCell 2 10 true)
private def x10RRRRRRRL := x10RRRRRRR.map (refineCell 2 11 false)

private def t10RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h10RRRRRRRL : Pass 10 x10RRRRRRRL :=
  ⟨t10RRRRRRRL, by decide +kernel⟩
private def x10RRRRRRRR := x10RRRRRRR.map (refineCell 2 11 true)

private def t10RRRRRRRR : Tree := (.test 2 12 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 13 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 14 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 3 11 7) (.move 3 10 7)))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))))))

private theorem h10RRRRRRRR : Pass 10 x10RRRRRRRR :=
  ⟨t10RRRRRRRR, by decide +kernel⟩

theorem checked20_10 : Covered 20 family20 10 11 :=
  sole (branch 2 4 h10L (branch 2 5 h10RL (branch 2 6 h10RRL (branch 2 7 h10RRRL (branch 2 8 h10RRRRL (branch 2 9 h10RRRRRL (branch 2 10 h10RRRRRRL (branch 2 11 h10RRRRRRRL h10RRRRRRRR))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_10
