import SunFamily20

/-! # All cases at the anchor site 9 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x9L := (start family20.fields).map (refineCell 2 4 false)

private def t9L : Tree := .keep

private theorem h9L : Pass 9 x9L :=
  ⟨t9L, by decide +kernel⟩
private def x9R := (start family20.fields).map (refineCell 2 4 true)
private def x9RL := x9R.map (refineCell 2 5 false)

private def t9RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 9 8) (.move 3 8 7))) (.test 5 2 (.test 7 1 (.move 1 9 8) (.test 7 2 (.move 1 9 8) (.move 2 9 7))) (.move 4 9 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 9 8) (.move 4 9 7))) (.test 5 2 (.test 7 1 (.move 1 9 8) (.test 7 2 (.move 1 9 8) (.move 2 9 7))) (.move 4 9 7))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 9 8) (.move 4 9 7))) (.test 5 2 (.test 7 1 (.move 1 9 8) (.test 7 2 (.move 1 9 8) (.move 2 9 7))) (.move 4 9 7)))))))

private theorem h9RL : Pass 9 x9RL :=
  ⟨t9RL, by decide +kernel⟩
private def x9RR := x9R.map (refineCell 2 5 true)
private def x9RRL := x9RR.map (refineCell 2 6 false)

private def t9RRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 9 8) (.move 3 8 7))) (.test 5 2 (.test 7 1 (.move 1 9 8) (.test 7 2 (.move 1 9 8) (.move 3 9 7))) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 9 8) (.move 6 9 6))) (.test 5 2 (.test 7 1 (.move 1 9 8) (.test 7 2 (.move 1 9 8) (.move 4 9 7))) (.test 7 1 (.test 11 1 (.move 6 8 6) (.move 4 9 7)) (.move 4 9 7)))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move 1 9 8) (.move 6 9 6))) (.test 5 2 (.test 7 1 (.move 1 9 8) (.test 7 2 (.move 1 9 8) (.move 4 9 7))) (.test 7 1 (.move 9 9 6) (.move 4 9 7))))))))

private theorem h9RRL : Pass 9 x9RRL :=
  ⟨t9RRL, by decide +kernel⟩
private def x9RRR := x9RR.map (refineCell 2 6 true)
private def x9RRRL := x9RRR.map (refineCell 2 7 false)

private def t9RRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

private theorem h9RRRL : Pass 9 x9RRRL :=
  ⟨t9RRRL, by decide +kernel⟩
private def x9RRRR := x9RRR.map (refineCell 2 7 true)
private def x9RRRRL := x9RRRR.map (refineCell 2 8 false)

private def t9RRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

private theorem h9RRRRL : Pass 9 x9RRRRL :=
  ⟨t9RRRRL, by decide +kernel⟩
private def x9RRRRR := x9RRRR.map (refineCell 2 8 true)
private def x9RRRRRL := x9RRRRR.map (refineCell 2 9 false)

private def t9RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

private theorem h9RRRRRL : Pass 9 x9RRRRRL :=
  ⟨t9RRRRRL, by decide +kernel⟩
private def x9RRRRRR := x9RRRRR.map (refineCell 2 9 true)
private def x9RRRRRRL := x9RRRRRR.map (refineCell 2 10 false)

private def t9RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

private theorem h9RRRRRRL : Pass 9 x9RRRRRRL :=
  ⟨t9RRRRRRL, by decide +kernel⟩
private def x9RRRRRRR := x9RRRRRR.map (refineCell 2 10 true)
private def x9RRRRRRRL := x9RRRRRRR.map (refineCell 2 11 false)

private def t9RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h9RRRRRRRL : Pass 9 x9RRRRRRRL :=
  ⟨t9RRRRRRRL, by decide +kernel⟩
private def x9RRRRRRRR := x9RRRRRRR.map (refineCell 2 11 true)

private def t9RRRRRRRR : Tree := (.test 2 12 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 13 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 14 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 3 8 7) (.move 3 9 7)))) (.test 3 5 (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.move 4 9 7) (.test 5 2 (.move 4 9 7) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))))))

private theorem h9RRRRRRRR : Pass 9 x9RRRRRRRR :=
  ⟨t9RRRRRRRR, by decide +kernel⟩

theorem checked20_9 : Covered 20 family20 9 10 :=
  sole (branch 2 4 h9L (branch 2 5 h9RL (branch 2 6 h9RRL (branch 2 7 h9RRRL (branch 2 8 h9RRRRL (branch 2 9 h9RRRRRL (branch 2 10 h9RRRRRRL (branch 2 11 h9RRRRRRRL h9RRRRRRRR))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_9
