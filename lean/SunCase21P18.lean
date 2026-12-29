import SunFamily21

/-! # All cases at the anchor site 18 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x18L := (start family21.fields).map (refineCell 2 4 false)

private def t18L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 5 12 7)))) (.test 7 2 (.test 11 1 .keep (.move 11 11 7)) (.move 7 11 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))) (.test 7 2 (.test 11 1 .keep (.move 11 11 7)) (.move 7 11 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))) (.move 9 11 7))))))))

private theorem h18L : Pass 18 x18L :=
  ⟨t18L, by decide +kernel⟩
private def x18R := (start family21.fields).map (refineCell 2 4 true)
private def x18RL := x18R.map (refineCell 2 5 false)

private def t18RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 11 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.test 11 2 (.test 13 1 .keep (.move 4 11 7)) (.move 2 14 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 12 7)) (.move 11 11 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 9 10 7))) (.test 5 2 (.test 7 1 .keep (.move 1 18 8)) (.move 9 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 13 7)) (.move 3 12 7)) (.move 11 11 7)) (.test 7 2 (.move 7 11 7) (.move 2 14 7))) (.test 5 2 (.test 7 1 (.move 5 12 7) (.move 1 18 8)) (.move 2 14 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 13 7) (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 14 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 14 7)))))))

private theorem h18RL : Pass 18 x18RL :=
  ⟨t18RL, by decide +kernel⟩
private def x18RR := x18R.map (refineCell 2 5 true)
private def x18RRL := x18RR.map (refineCell 2 6 false)

private def t18RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 11 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 12 7)) (.move 2 14 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 6 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 13 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 13 7)))))))

private theorem h18RRL : Pass 18 x18RRL :=
  ⟨t18RRL, by decide +kernel⟩
private def x18RRR := x18RR.map (refineCell 2 6 true)
private def x18RRRL := x18RRR.map (refineCell 2 7 false)

private def t18RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 11 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 11 7)))))))

private theorem h18RRRL : Pass 18 x18RRRL :=
  ⟨t18RRRL, by decide +kernel⟩
private def x18RRRR := x18RRR.map (refineCell 2 7 true)
private def x18RRRRL := x18RRRR.map (refineCell 2 8 false)

private def t18RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h18RRRRL : Pass 18 x18RRRRL :=
  ⟨t18RRRRL, by decide +kernel⟩
private def x18RRRRR := x18RRRR.map (refineCell 2 8 true)
private def x18RRRRRL := x18RRRRR.map (refineCell 2 9 false)

private def t18RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h18RRRRRL : Pass 18 x18RRRRRL :=
  ⟨t18RRRRRL, by decide +kernel⟩
private def x18RRRRRR := x18RRRRR.map (refineCell 2 9 true)
private def x18RRRRRRL := x18RRRRRR.map (refineCell 2 10 false)

private def t18RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h18RRRRRRL : Pass 18 x18RRRRRRL :=
  ⟨t18RRRRRRL, by decide +kernel⟩
private def x18RRRRRRR := x18RRRRRR.map (refineCell 2 10 true)
private def x18RRRRRRRL := x18RRRRRRR.map (refineCell 2 11 false)

private def t18RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h18RRRRRRRL : Pass 18 x18RRRRRRRL :=
  ⟨t18RRRRRRRL, by decide +kernel⟩
private def x18RRRRRRRR := x18RRRRRRR.map (refineCell 2 11 true)
private def x18RRRRRRRRL := x18RRRRRRRR.map (refineCell 2 12 false)

private def t18RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h18RRRRRRRRL : Pass 18 x18RRRRRRRRL :=
  ⟨t18RRRRRRRRL, by decide +kernel⟩
private def x18RRRRRRRRR := x18RRRRRRRR.map (refineCell 2 12 true)

private def t18RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.move 4 12 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

private theorem h18RRRRRRRRR : Pass 18 x18RRRRRRRRR :=
  ⟨t18RRRRRRRRR, by decide +kernel⟩

theorem checked21_18 : Covered 21 family21 18 19 :=
  sole (branch 2 4 h18L (branch 2 5 h18RL (branch 2 6 h18RRL (branch 2 7 h18RRRL (branch 2 8 h18RRRRL (branch 2 9 h18RRRRRL (branch 2 10 h18RRRRRRL (branch 2 11 h18RRRRRRRL (branch 2 12 h18RRRRRRRRL h18RRRRRRRRR)))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_18
