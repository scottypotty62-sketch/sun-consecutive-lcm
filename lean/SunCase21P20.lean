import SunFamily21

/-! # All cases at the anchor site 20 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x20L := (start family21.fields).map (refineCell 2 4 false)

private def t20L : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.test 17 1 .keep (.move 77 10 6))))))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 21 10 7)))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 49 10 6)) (.test 13 1 (.test 17 1 .keep (.move 11 10 7)) (.move 11 10 7)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 12 7)) (.test 11 2 (.test 13 1 .keep (.move 7 11 7)) (.move 3 13 7))))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 17 11 7))) (.test 17 1 .keep (.move 5 12 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 5 12 7)) (.move 5 12 7)) (.test 13 1 (.test 17 1 .keep (.move 5 12 7)) (.move 5 12 7)))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 12 7)) (.move 5 12 7)) (.move 11 11 7)) (.move 7 11 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 21 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 12 7)) (.move 3 13 7)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 3 13 7))) (.test 17 1 .keep (.move 5 12 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 3 13 7)) (.move 5 12 7)) (.move 33 10 6))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 12 7)) (.move 5 12 7)) (.move 11 11 7)) (.move 7 11 7))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 9 10 7))) (.test 11 2 (.test 13 1 .keep (.move 9 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 12 7)) (.move 3 13 7)))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.test 19 1 .keep (.move 3 13 7))) (.test 17 1 .keep (.move 5 12 7))) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 3 13 7)) (.move 5 12 7)) (.move 33 10 6))) (.move 9 11 7))))))))

private theorem h20L : Pass 20 x20L :=
  ⟨t20L, by decide +kernel⟩
private def x20R := (start family21.fields).map (refineCell 2 4 true)
private def x20RL := x20R.map (refineCell 2 5 false)

private def t20RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move 7 11 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move 9 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 15 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 15 7))) (.move 2 15 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 15 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 15 7)))))))

private theorem h20RL : Pass 20 x20RL :=
  ⟨t20RL, by decide +kernel⟩
private def x20RR := x20R.map (refineCell 2 5 true)
private def x20RRL := x20RR.map (refineCell 2 6 false)

private def t20RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 18 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 15 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 15 7))) (.move 6 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 13 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 13 7)))))))

private theorem h20RRL : Pass 20 x20RRL :=
  ⟨t20RRL, by decide +kernel⟩
private def x20RRR := x20RR.map (refineCell 2 6 true)
private def x20RRRL := x20RRR.map (refineCell 2 7 false)

private def t20RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 13 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 (.test 19 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 11 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 11 7)))))))

private theorem h20RRRL : Pass 20 x20RRRL :=
  ⟨t20RRRL, by decide +kernel⟩
private def x20RRRR := x20RRR.map (refineCell 2 7 true)
private def x20RRRRL := x20RRRR.map (refineCell 2 8 false)

private def t20RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 13 7))) (.move 8 11 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 32 10 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 32 10 7)))))))

private theorem h20RRRRL : Pass 20 x20RRRRL :=
  ⟨t20RRRRL, by decide +kernel⟩
private def x20RRRRR := x20RRRR.map (refineCell 2 8 true)
private def x20RRRRRL := x20RRRRR.map (refineCell 2 9 false)

private def t20RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 16 10 7)) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.move 16 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 13 7))) (.move 8 11 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 16 10 7) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 32 10 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 32 10 7)))))))

private theorem h20RRRRRL : Pass 20 x20RRRRRL :=
  ⟨t20RRRRRL, by decide +kernel⟩
private def x20RRRRRR := x20RRRRR.map (refineCell 2 9 true)
private def x20RRRRRRL := x20RRRRRR.map (refineCell 2 10 false)

private def t20RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h20RRRRRRL : Pass 20 x20RRRRRRL :=
  ⟨t20RRRRRRL, by decide +kernel⟩
private def x20RRRRRRR := x20RRRRRR.map (refineCell 2 10 true)
private def x20RRRRRRRL := x20RRRRRRR.map (refineCell 2 11 false)

private def t20RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h20RRRRRRRL : Pass 20 x20RRRRRRRL :=
  ⟨t20RRRRRRRL, by decide +kernel⟩
private def x20RRRRRRRR := x20RRRRRRR.map (refineCell 2 11 true)
private def x20RRRRRRRRL := x20RRRRRRRR.map (refineCell 2 12 false)

private def t20RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h20RRRRRRRRL : Pass 20 x20RRRRRRRRL :=
  ⟨t20RRRRRRRRL, by decide +kernel⟩
private def x20RRRRRRRRR := x20RRRRRRRR.map (refineCell 2 12 true)
private def x20RRRRRRRRRL := x20RRRRRRRRR.map (refineCell 2 13 false)

private def t20RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h20RRRRRRRRRL : Pass 20 x20RRRRRRRRRL :=
  ⟨t20RRRRRRRRRL, by decide +kernel⟩
private def x20RRRRRRRRRR := x20RRRRRRRRR.map (refineCell 2 13 true)

private def t20RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 13 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 13 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5)))))))))))

private theorem h20RRRRRRRRRR : Pass 20 x20RRRRRRRRRR :=
  ⟨t20RRRRRRRRRR, by decide +kernel⟩

theorem checked21_20 : Covered 21 family21 20 21 :=
  sole (branch 2 4 h20L (branch 2 5 h20RL (branch 2 6 h20RRL (branch 2 7 h20RRRL (branch 2 8 h20RRRRL (branch 2 9 h20RRRRRL (branch 2 10 h20RRRRRRL (branch 2 11 h20RRRRRRRL (branch 2 12 h20RRRRRRRRL (branch 2 13 h20RRRRRRRRRL h20RRRRRRRRRR))))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_20
