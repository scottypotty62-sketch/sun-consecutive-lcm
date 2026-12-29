import SunFamily21

/-! # All cases at the anchor site 0 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x0L := (start family21.fields).map (refineCell 2 4 false)

private def t0L : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 77 10 6))))))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 21 10 7)))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 49 10 6)) (.test 13 1 (.test 17 1 .keep (.move 11 10 7)) (.move 11 10 7)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.test 11 2 (.test 13 1 .keep (.move 7 9 7)) (.move 3 7 7))))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 17 9 7))) (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)) (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 21 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.move 3 7 7)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 3 7 7))) (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 5 8 7)) (.move 33 10 6))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 8 7)) (.move 5 8 7)) (.move 11 9 7)) (.move 7 9 7))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 9 10 7))) (.test 11 2 (.test 13 1 .keep (.move 9 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 8 7)) (.move 3 7 7)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 3 7 7))) (.test 17 1 .keep (.move 5 8 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 5 8 7)) (.move 33 10 6))) (.move 9 9 7))))))))

private theorem h0L : Pass 0 x0L :=
  ⟨t0L, by decide +kernel⟩
private def x0R := (start family21.fields).map (refineCell 2 4 true)
private def x0RL := x0R.map (refineCell 2 5 false)

private def t0RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 9 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 9 9 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 5 7))) (.move 2 5 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 5 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 5 7)))))))

private theorem h0RL : Pass 0 x0RL :=
  ⟨t0RL, by decide +kernel⟩
private def x0RR := x0R.map (refineCell 2 5 true)
private def x0RRL := x0RR.map (refineCell 2 6 false)

private def t0RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 18 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 15 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 5 7))) (.move 6 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 7 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 7 7)))))))

private theorem h0RRL : Pass 0 x0RRL :=
  ⟨t0RRL, by decide +kernel⟩
private def x0RRR := x0RR.map (refineCell 2 6 true)
private def x0RRRL := x0RRR.map (refineCell 2 7 false)

private def t0RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)) (.move 7 9 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 9 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 9 7)))))))

private theorem h0RRRL : Pass 0 x0RRRL :=
  ⟨t0RRRL, by decide +kernel⟩
private def x0RRRR := x0RRR.map (refineCell 2 7 true)
private def x0RRRRL := x0RRRR.map (refineCell 2 8 false)

private def t0RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 5 7)) (.move 2 5 7)) (.move 2 5 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 5 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 32 10 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 32 10 7)))))))

private theorem h0RRRRL : Pass 0 x0RRRRL :=
  ⟨t0RRRRL, by decide +kernel⟩
private def x0RRRRR := x0RRRR.map (refineCell 2 8 true)
private def x0RRRRRL := x0RRRRR.map (refineCell 2 9 false)

private def t0RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 16 10 7)) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.move 16 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 8 7))) (.move 8 9 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 10 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 32 10 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 32 10 7)))))))

private theorem h0RRRRRL : Pass 0 x0RRRRRL :=
  ⟨t0RRRRRL, by decide +kernel⟩
private def x0RRRRRR := x0RRRRR.map (refineCell 2 9 true)
private def x0RRRRRRL := x0RRRRRR.map (refineCell 2 10 false)

private def t0RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h0RRRRRRL : Pass 0 x0RRRRRRL :=
  ⟨t0RRRRRRL, by decide +kernel⟩
private def x0RRRRRRR := x0RRRRRR.map (refineCell 2 10 true)
private def x0RRRRRRRL := x0RRRRRRR.map (refineCell 2 11 false)

private def t0RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h0RRRRRRRL : Pass 0 x0RRRRRRRL :=
  ⟨t0RRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRR := x0RRRRRRR.map (refineCell 2 11 true)
private def x0RRRRRRRRL := x0RRRRRRRR.map (refineCell 2 12 false)

private def t0RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h0RRRRRRRRL : Pass 0 x0RRRRRRRRL :=
  ⟨t0RRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRR := x0RRRRRRRR.map (refineCell 2 12 true)
private def x0RRRRRRRRRL := x0RRRRRRRRR.map (refineCell 2 13 false)

private def t0RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h0RRRRRRRRRL : Pass 0 x0RRRRRRRRRL :=
  ⟨t0RRRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRRR := x0RRRRRRRRR.map (refineCell 2 13 true)

private def t0RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 8 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 5 7))) (.move 4 8 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 9 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5)))))))))))

private theorem h0RRRRRRRRRR : Pass 0 x0RRRRRRRRRR :=
  ⟨t0RRRRRRRRRR, by decide +kernel⟩

theorem checked21_0 : Covered 21 family21 0 1 :=
  sole (branch 2 4 h0L (branch 2 5 h0RL (branch 2 6 h0RRL (branch 2 7 h0RRRL (branch 2 8 h0RRRRL (branch 2 9 h0RRRRRL (branch 2 10 h0RRRRRRL (branch 2 11 h0RRRRRRRL (branch 2 12 h0RRRRRRRRL (branch 2 13 h0RRRRRRRRRL h0RRRRRRRRRR))))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_0
