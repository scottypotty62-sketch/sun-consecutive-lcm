import SunFamily21

/-! # All cases at the anchor site 16 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x16L := (start family21.fields).map (refineCell 2 4 false)

private def t16L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 11 7))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 7 11 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 9 11 7))))))))

private theorem h16L : Pass 16 x16L :=
  ⟨t16L, by decide +kernel⟩
private def x16R := (start family21.fields).map (refineCell 2 4 true)
private def x16RL := x16R.map (refineCell 2 5 false)

private def t16RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 2 13 7))))) (.test 7 1 (.test 11 1 .keep (.move 11 11 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 3 11 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 3 12 7))) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 3 12 7)) (.move 11 11 7)) (.move 7 10 7)) (.test 5 2 (.test 7 1 (.move 5 11 7) (.move 7 10 7)) (.move 2 13 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.move 7 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 13 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 13 7)))))))

private theorem h16RL : Pass 16 x16RL :=
  ⟨t16RL, by decide +kernel⟩
private def x16RR := x16R.map (refineCell 2 5 true)
private def x16RRL := x16RR.map (refineCell 2 6 false)

private def t16RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 7 1 (.test 11 1 .keep (.move 2 13 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 13 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 8 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 8 11 7)))))))

private theorem h16RRL : Pass 16 x16RRL :=
  ⟨t16RRL, by decide +kernel⟩
private def x16RRR := x16RR.map (refineCell 2 6 true)
private def x16RRRL := x16RRR.map (refineCell 2 7 false)

private def t16RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 7 10 7)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 7 1 (.test 11 1 .keep (.move 2 13 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 13 7) (.move 7 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 16 10 7)))))))

private theorem h16RRRL : Pass 16 x16RRRL :=
  ⟨t16RRRL, by decide +kernel⟩
private def x16RRRR := x16RRR.map (refineCell 2 7 true)
private def x16RRRRL := x16RRRR.map (refineCell 2 8 false)

private def t16RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 8 11 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7)))))))

private theorem h16RRRRL : Pass 16 x16RRRRL :=
  ⟨t16RRRRL, by decide +kernel⟩
private def x16RRRRR := x16RRRR.map (refineCell 2 8 true)
private def x16RRRRRL := x16RRRRR.map (refineCell 2 9 false)

private def t16RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 8 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 8 11 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 32 10 7)))))))

private theorem h16RRRRRL : Pass 16 x16RRRRRL :=
  ⟨t16RRRRRL, by decide +kernel⟩
private def x16RRRRRR := x16RRRRR.map (refineCell 2 9 true)
private def x16RRRRRRL := x16RRRRRR.map (refineCell 2 10 false)

private def t16RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h16RRRRRRL : Pass 16 x16RRRRRRL :=
  ⟨t16RRRRRRL, by decide +kernel⟩
private def x16RRRRRRR := x16RRRRRR.map (refineCell 2 10 true)
private def x16RRRRRRRL := x16RRRRRRR.map (refineCell 2 11 false)

private def t16RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h16RRRRRRRL : Pass 16 x16RRRRRRRL :=
  ⟨t16RRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRR := x16RRRRRRR.map (refineCell 2 11 true)
private def x16RRRRRRRRL := x16RRRRRRRR.map (refineCell 2 12 false)

private def t16RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h16RRRRRRRRL : Pass 16 x16RRRRRRRRL :=
  ⟨t16RRRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRRR := x16RRRRRRRR.map (refineCell 2 12 true)

private def t16RRRRRRRRR : Tree := (.test 2 13 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 32 10 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.move 9 11 7))) (.test 5 1 (.move 6 10 7) (.test 5 2 (.move 6 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))

private theorem h16RRRRRRRRR : Pass 16 x16RRRRRRRRR :=
  ⟨t16RRRRRRRRR, by decide +kernel⟩

theorem checked21_16 : Covered 21 family21 16 17 :=
  sole (branch 2 4 h16L (branch 2 5 h16RL (branch 2 6 h16RRL (branch 2 7 h16RRRL (branch 2 8 h16RRRRL (branch 2 9 h16RRRRRL (branch 2 10 h16RRRRRRL (branch 2 11 h16RRRRRRRL (branch 2 12 h16RRRRRRRRL h16RRRRRRRRR)))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_16
