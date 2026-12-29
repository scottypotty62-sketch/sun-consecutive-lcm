import SunFamily21

/-! # All cases at the anchor site 11 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x11L := (start family21.fields).map (refineCell 2 4 false)

private def t11L : Tree := .keep

private theorem h11L : Pass 11 x11L :=
  ⟨t11L, by decide +kernel⟩
private def x11R := (start family21.fields).map (refineCell 2 4 true)
private def x11RL := x11R.map (refineCell 2 5 false)

private def t11RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 4 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 4 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 4 10 7)))))))

private theorem h11RL : Pass 11 x11RL :=
  ⟨t11RL, by decide +kernel⟩
private def x11RR := x11R.map (refineCell 2 5 true)
private def x11RRL := x11RR.map (refineCell 2 6 false)

private def t11RRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move 7 10 7)) (.test 5 2 (.move 5 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7)))))))

private theorem h11RRL : Pass 11 x11RRL :=
  ⟨t11RRL, by decide +kernel⟩
private def x11RRR := x11RR.map (refineCell 2 6 true)
private def x11RRRL := x11RRR.map (refineCell 2 7 false)

private def t11RRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 8 10 7)))))))

private theorem h11RRRL : Pass 11 x11RRRL :=
  ⟨t11RRRL, by decide +kernel⟩
private def x11RRRR := x11RRR.map (refineCell 2 7 true)
private def x11RRRRL := x11RRRR.map (refineCell 2 8 false)

private def t11RRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7)))))))

private theorem h11RRRRL : Pass 11 x11RRRRL :=
  ⟨t11RRRRL, by decide +kernel⟩
private def x11RRRRR := x11RRRR.map (refineCell 2 8 true)
private def x11RRRRRL := x11RRRRR.map (refineCell 2 9 false)

private def t11RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 32 10 7)))))))

private theorem h11RRRRRL : Pass 11 x11RRRRRL :=
  ⟨t11RRRRRL, by decide +kernel⟩
private def x11RRRRRR := x11RRRRR.map (refineCell 2 9 true)
private def x11RRRRRRL := x11RRRRRR.map (refineCell 2 10 false)

private def t11RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h11RRRRRRL : Pass 11 x11RRRRRRL :=
  ⟨t11RRRRRRL, by decide +kernel⟩
private def x11RRRRRRR := x11RRRRRR.map (refineCell 2 10 true)

private def t11RRRRRRR : Tree := (.test 2 11 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6))))))))) (.test 2 12 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 13 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 14 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.move 4 10 7) (.test 5 2 (.move 4 10 7) (.move 6 10 7))) (.test 3 5 (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.move 9 10 7))) (.test 5 1 (.move 3 10 7) (.test 5 2 (.move 3 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))))))))

private theorem h11RRRRRRR : Pass 11 x11RRRRRRR :=
  ⟨t11RRRRRRR, by decide +kernel⟩

theorem checked21_11 : Covered 21 family21 11 12 :=
  sole (branch 2 4 h11L (branch 2 5 h11RL (branch 2 6 h11RRL (branch 2 7 h11RRRL (branch 2 8 h11RRRRL (branch 2 9 h11RRRRRL (branch 2 10 h11RRRRRRL h11RRRRRRR)))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_11
