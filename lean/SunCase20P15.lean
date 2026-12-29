import SunFamily20

/-! # All cases at the anchor site 15 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x15L := (start family20.fields).map (refineCell 2 4 false)

private def t15L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 12 7)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 12 7)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 9 10 6)))))))))

private theorem h15L : Pass 15 x15L :=
  ⟨t15L, by decide +kernel⟩
private def x15R := (start family20.fields).map (refineCell 2 4 true)
private def x15RL := x15R.map (refineCell 2 5 false)

private def t15RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 4 10 7)) (.test 7 2 (.test 11 1 .keep (.move 4 10 7)) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 4 10 7)) (.test 7 2 (.test 11 1 .keep (.move 3 10 7)) (.move 2 12 7))) (.move 2 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.move 2 12 7))) (.test 5 1 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.test 5 2 (.test 7 1 (.move 3 11 7) (.test 7 2 (.move 3 11 7) (.move 2 12 7))) (.move 2 12 7)))))))

private theorem h15RL : Pass 15 x15RL :=
  ⟨t15RL, by decide +kernel⟩
private def x15RR := x15R.map (refineCell 2 5 true)
private def x15RRL := x15RR.map (refineCell 2 6 false)

private def t15RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 2 12 7))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 3 11 7))) (.test 5 2 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 3 11 7))) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 4 12 7))) (.test 5 2 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 4 11 7))) (.move 4 12 7))) (.test 5 1 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 4 12 7))) (.test 5 2 (.test 7 1 (.move 2 12 7) (.test 7 2 (.move 2 12 7) (.move 4 11 7))) (.move 4 12 7)))))))

private theorem h15RRL : Pass 15 x15RRL :=
  ⟨t15RRL, by decide +kernel⟩
private def x15RRR := x15RR.map (refineCell 2 6 true)
private def x15RRRL := x15RRR.map (refineCell 2 7 false)

private def t15RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 12 10 6) (.test 7 2 (.move 12 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 9 10 6) (.test 7 2 (.move 9 10 6) (.move 32 10 6)))))))))

private theorem h15RRRL : Pass 15 x15RRRL :=
  ⟨t15RRRL, by decide +kernel⟩
private def x15RRRR := x15RRR.map (refineCell 2 7 true)
private def x15RRRRL := x15RRRR.map (refineCell 2 8 false)

private def t15RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h15RRRRL : Pass 15 x15RRRRL :=
  ⟨t15RRRRL, by decide +kernel⟩
private def x15RRRRR := x15RRRR.map (refineCell 2 8 true)
private def x15RRRRRL := x15RRRRR.map (refineCell 2 9 false)

private def t15RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h15RRRRRL : Pass 15 x15RRRRRL :=
  ⟨t15RRRRRL, by decide +kernel⟩
private def x15RRRRRR := x15RRRRR.map (refineCell 2 9 true)
private def x15RRRRRRL := x15RRRRRR.map (refineCell 2 10 false)

private def t15RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 64 10 6)))))))))

private theorem h15RRRRRRL : Pass 15 x15RRRRRRL :=
  ⟨t15RRRRRRL, by decide +kernel⟩
private def x15RRRRRRR := x15RRRRRR.map (refineCell 2 10 true)
private def x15RRRRRRRL := x15RRRRRRR.map (refineCell 2 11 false)

private def t15RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h15RRRRRRRL : Pass 15 x15RRRRRRRL :=
  ⟨t15RRRRRRRL, by decide +kernel⟩
private def x15RRRRRRRR := x15RRRRRRR.map (refineCell 2 11 true)

private def t15RRRRRRRR : Tree := (.test 2 12 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 13 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 4 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 2 12 7))) (.test 3 4 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.move 3 11 7))) (.test 3 5 (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.move 4 11 7) (.test 5 2 (.move 4 11 7) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))))))

private theorem h15RRRRRRRR : Pass 15 x15RRRRRRRR :=
  ⟨t15RRRRRRRR, by decide +kernel⟩

theorem checked20_15 : Covered 20 family20 15 16 :=
  sole (branch 2 4 h15L (branch 2 5 h15RL (branch 2 6 h15RRL (branch 2 7 h15RRRL (branch 2 8 h15RRRRL (branch 2 9 h15RRRRRL (branch 2 10 h15RRRRRRL (branch 2 11 h15RRRRRRRL h15RRRRRRRR))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_15
