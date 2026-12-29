import SunFamily20

/-! # All cases at the anchor site 13 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x13L := (start family20.fields).map (refineCell 2 4 false)

private def t13L : Tree := .keep

private theorem h13L : Pass 13 x13L :=
  ⟨t13L, by decide +kernel⟩
private def x13R := (start family20.fields).map (refineCell 2 4 true)
private def x13RL := x13R.map (refineCell 2 5 false)

private def t13RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 (.move 1 13 8) (.move 4 10 7))))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 7)) (.test 7 2 (.test 11 1 (.move 1 13 8) (.move 4 10 7)) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 3 10 7)) (.test 7 2 (.test 11 1 (.move 1 13 8) (.move 2 10 7)) (.move 2 12 7))) (.move 2 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.move 2 12 7))) (.test 5 1 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.move 2 12 7)))))))

private theorem h13RL : Pass 13 x13RL :=
  ⟨t13RL, by decide +kernel⟩
private def x13RR := x13R.map (refineCell 2 5 true)
private def x13RRL := x13RR.map (refineCell 2 6 false)

private def t13RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 11 7) (.test 7 2 (.move 2 11 7) (.move 3 11 7))) (.test 5 2 (.test 7 1 (.move 2 11 7) (.test 7 2 (.move 2 11 7) (.move 3 11 7))) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 11 7) (.test 7 2 (.move 2 11 7) (.move 6 10 6))) (.test 5 2 (.test 7 1 (.move 2 11 7) (.test 7 2 (.move 2 11 7) (.move 4 10 7))) (.test 7 1 (.test 11 1 (.move 2 11 7) (.move 4 10 7)) (.move 4 10 7)))) (.test 5 1 (.test 7 1 (.move 2 11 7) (.test 7 2 (.move 2 11 7) (.move 6 10 6))) (.test 5 2 (.test 7 1 (.move 2 11 7) (.test 7 2 (.move 2 11 7) (.move 4 10 7))) (.test 7 1 (.move 9 10 6) (.move 4 10 7))))))))

private theorem h13RRL : Pass 13 x13RRL :=
  ⟨t13RRL, by decide +kernel⟩
private def x13RRR := x13RR.map (refineCell 2 6 true)
private def x13RRRL := x13RRR.map (refineCell 2 7 false)

private def t13RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 12 10 6) (.test 7 2 (.move 12 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 9 10 6) (.test 7 2 (.move 9 10 6) (.move 32 10 6)))))))))

private theorem h13RRRL : Pass 13 x13RRRL :=
  ⟨t13RRRL, by decide +kernel⟩
private def x13RRRR := x13RRR.map (refineCell 2 7 true)
private def x13RRRRL := x13RRRR.map (refineCell 2 8 false)

private def t13RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h13RRRRL : Pass 13 x13RRRRL :=
  ⟨t13RRRRL, by decide +kernel⟩
private def x13RRRRR := x13RRRR.map (refineCell 2 8 true)
private def x13RRRRRL := x13RRRRR.map (refineCell 2 9 false)

private def t13RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h13RRRRRL : Pass 13 x13RRRRRL :=
  ⟨t13RRRRRL, by decide +kernel⟩
private def x13RRRRRR := x13RRRRR.map (refineCell 2 9 true)
private def x13RRRRRRL := x13RRRRRR.map (refineCell 2 10 false)

private def t13RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 64 10 6)))))))))

private theorem h13RRRRRRL : Pass 13 x13RRRRRRL :=
  ⟨t13RRRRRRL, by decide +kernel⟩
private def x13RRRRRRR := x13RRRRRR.map (refineCell 2 10 true)
private def x13RRRRRRRL := x13RRRRRRR.map (refineCell 2 11 false)

private def t13RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h13RRRRRRRL : Pass 13 x13RRRRRRRL :=
  ⟨t13RRRRRRRL, by decide +kernel⟩
private def x13RRRRRRRR := x13RRRRRRR.map (refineCell 2 11 true)
private def x13RRRRRRRRL := x13RRRRRRRR.map (refineCell 2 12 false)

private def t13RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h13RRRRRRRRL : Pass 13 x13RRRRRRRRL :=
  ⟨t13RRRRRRRRL, by decide +kernel⟩
private def x13RRRRRRRRR := x13RRRRRRRR.map (refineCell 2 12 true)

private def t13RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 2 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 1 13 8)) (.move 1 13 8)) (.test 5 2 (.move 1 13 8) (.move 2 11 7))) (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))))))

private theorem h13RRRRRRRRR : Pass 13 x13RRRRRRRRR :=
  ⟨t13RRRRRRRRR, by decide +kernel⟩

theorem checked20_13 : Covered 20 family20 13 14 :=
  sole (branch 2 4 h13L (branch 2 5 h13RL (branch 2 6 h13RRL (branch 2 7 h13RRRL (branch 2 8 h13RRRRL (branch 2 9 h13RRRRRL (branch 2 10 h13RRRRRRL (branch 2 11 h13RRRRRRRL (branch 2 12 h13RRRRRRRRL h13RRRRRRRRR)))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_13
