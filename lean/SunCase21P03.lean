import SunFamily21

/-! # All cases at the anchor site 3 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x3L := (start family21.fields).map (refineCell 2 4 false)

private def t3L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 9 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 9 9 7))))))))

private theorem h3L : Pass 3 x3L :=
  ⟨t3L, by decide +kernel⟩
private def x3R := (start family21.fields).map (refineCell 2 4 true)
private def x3RL := x3R.map (refineCell 2 5 false)

private def t3RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 2 7 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 9 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 3 8 7))) (.move 9 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 8 7)) (.move 3 8 7)) (.move 11 9 7)) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 5 9 7) (.move 7 10 7)) (.move 2 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 8 7) (.move 7 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 7 7)))))))

private theorem h3RL : Pass 3 x3RL :=
  ⟨t3RL, by decide +kernel⟩
private def x3RR := x3R.map (refineCell 2 5 true)
private def x3RRL := x3RR.map (refineCell 2 6 false)

private def t3RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 5 8 7)) (.move 2 7 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 6 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 8 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 8 9 7)))))))

private theorem h3RRL : Pass 3 x3RRL :=
  ⟨t3RRL, by decide +kernel⟩
private def x3RRR := x3RR.map (refineCell 2 6 true)
private def x3RRRL := x3RRR.map (refineCell 2 7 false)

private def t3RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 7 7)) (.move 4 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 7 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 10 7)))))))

private theorem h3RRRL : Pass 3 x3RRRL :=
  ⟨t3RRRL, by decide +kernel⟩
private def x3RRRR := x3RRR.map (refineCell 2 7 true)
private def x3RRRRL := x3RRRR.map (refineCell 2 8 false)

private def t3RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h3RRRRL : Pass 3 x3RRRRL :=
  ⟨t3RRRRL, by decide +kernel⟩
private def x3RRRRR := x3RRRR.map (refineCell 2 8 true)
private def x3RRRRRL := x3RRRRR.map (refineCell 2 9 false)

private def t3RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h3RRRRRL : Pass 3 x3RRRRRL :=
  ⟨t3RRRRRL, by decide +kernel⟩
private def x3RRRRRR := x3RRRRR.map (refineCell 2 9 true)
private def x3RRRRRRL := x3RRRRRR.map (refineCell 2 10 false)

private def t3RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h3RRRRRRL : Pass 3 x3RRRRRRL :=
  ⟨t3RRRRRRL, by decide +kernel⟩
private def x3RRRRRRR := x3RRRRRR.map (refineCell 2 10 true)
private def x3RRRRRRRL := x3RRRRRRR.map (refineCell 2 11 false)

private def t3RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h3RRRRRRRL : Pass 3 x3RRRRRRRL :=
  ⟨t3RRRRRRRL, by decide +kernel⟩
private def x3RRRRRRRR := x3RRRRRRR.map (refineCell 2 11 true)
private def x3RRRRRRRRL := x3RRRRRRRR.map (refineCell 2 12 false)

private def t3RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h3RRRRRRRRL : Pass 3 x3RRRRRRRRL :=
  ⟨t3RRRRRRRRL, by decide +kernel⟩
private def x3RRRRRRRRR := x3RRRRRRRR.map (refineCell 2 12 true)

private def t3RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 7 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 8 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

private theorem h3RRRRRRRRR : Pass 3 x3RRRRRRRRR :=
  ⟨t3RRRRRRRRR, by decide +kernel⟩

theorem checked21_3 : Covered 21 family21 3 4 :=
  sole (branch 2 4 h3L (branch 2 5 h3RL (branch 2 6 h3RRL (branch 2 7 h3RRRL (branch 2 8 h3RRRRL (branch 2 9 h3RRRRRL (branch 2 10 h3RRRRRRL (branch 2 11 h3RRRRRRRL (branch 2 12 h3RRRRRRRRL h3RRRRRRRRR)))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_3
