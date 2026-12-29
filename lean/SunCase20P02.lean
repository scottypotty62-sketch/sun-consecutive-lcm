import SunFamily20

/-! # All cases at the anchor site 2 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x2L := (start family20.fields).map (refineCell 2 4 false)

private def t2L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 7 7)) (.move 3 7 7)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 3 7 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 3 7 7)))))))))

private theorem h2L : Pass 2 x2L :=
  ⟨t2L, by decide +kernel⟩
private def x2R := (start family20.fields).map (refineCell 2 4 true)
private def x2RL := x2R.map (refineCell 2 5 false)

private def t2RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 8 6))) (.test 11 2 (.test 13 1 .keep (.move 4 8 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 5 9 6)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 8 6))) (.test 11 2 (.test 13 1 .keep (.move 4 8 7)) (.move 11 9 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 7 9 6)) (.move 2 6 7))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 3 8 7))) (.test 5 2 (.test 7 1 .keep (.move 1 2 8)) (.move 3 8 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 7 7)) (.move 3 7 7)) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 3 7 7)) (.move 2 6 7))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 3 7 7)) (.move 7 9 6)) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 6 7)) (.move 2 7 7)) (.move 5 9 6)) (.move 1 2 8)) (.move 2 6 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.move 1 2 8)) (.move 2 6 7))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 2 6 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.move 1 2 8)) (.move 2 6 7)))))))

private theorem h2RL : Pass 2 x2RL :=
  ⟨t2RL, by decide +kernel⟩
private def x2RR := x2R.map (refineCell 2 5 true)
private def x2RRL := x2RR.map (refineCell 2 6 false)

private def t2RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 5 7))) (.test 11 2 (.test 13 1 .keep (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 2 6 7)) (.move 2 6 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 6 7))) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move 2 6 7) (.test 11 2 (.move 2 6 7) (.move 3 7 7))) (.test 7 2 (.test 11 1 (.move 2 6 7) (.move 7 9 6)) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.move 2 6 7) (.move 5 9 6)) (.test 7 2 (.test 11 1 (.move 2 6 7) (.move 5 9 6)) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.move 4 7 7))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 4 7 7))) (.move 4 7 7)))))))

private theorem h2RRL : Pass 2 x2RRL :=
  ⟨t2RRL, by decide +kernel⟩
private def x2RRR := x2RR.map (refineCell 2 6 true)
private def x2RRRL := x2RRR.map (refineCell 2 7 false)

private def t2RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.test 11 2 (.test 13 1 .keep (.move 2 5 7)) (.move 11 9 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 12 9 6) (.test 7 2 (.move 12 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 9 9 6) (.test 7 2 (.move 9 9 6) (.move 32 9 6)))))))))

private theorem h2RRRL : Pass 2 x2RRRL :=
  ⟨t2RRRL, by decide +kernel⟩
private def x2RRRR := x2RRR.map (refineCell 2 7 true)
private def x2RRRRL := x2RRRR.map (refineCell 2 8 false)

private def t2RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 8 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

private theorem h2RRRRL : Pass 2 x2RRRRL :=
  ⟨t2RRRRL, by decide +kernel⟩
private def x2RRRRR := x2RRRR.map (refineCell 2 8 true)
private def x2RRRRRL := x2RRRRR.map (refineCell 2 9 false)

private def t2RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 8 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 8 9 6) (.test 7 2 (.move 8 9 6) (.move 32 9 6)))))))))

private theorem h2RRRRRL : Pass 2 x2RRRRRL :=
  ⟨t2RRRRRL, by decide +kernel⟩
private def x2RRRRRR := x2RRRRR.map (refineCell 2 9 true)
private def x2RRRRRRL := x2RRRRRR.map (refineCell 2 10 false)

private def t2RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 64 9 6)))))))))

private theorem h2RRRRRRL : Pass 2 x2RRRRRRL :=
  ⟨t2RRRRRRL, by decide +kernel⟩
private def x2RRRRRRR := x2RRRRRR.map (refineCell 2 10 true)
private def x2RRRRRRRL := x2RRRRRRR.map (refineCell 2 11 false)

private def t2RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h2RRRRRRRL : Pass 2 x2RRRRRRRL :=
  ⟨t2RRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRR := x2RRRRRRR.map (refineCell 2 11 true)
private def x2RRRRRRRRL := x2RRRRRRRR.map (refineCell 2 12 false)

private def t2RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h2RRRRRRRRL : Pass 2 x2RRRRRRRRL :=
  ⟨t2RRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRR := x2RRRRRRRR.map (refineCell 2 12 true)
private def x2RRRRRRRRRL := x2RRRRRRRRR.map (refineCell 2 13 false)

private def t2RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h2RRRRRRRRRL : Pass 2 x2RRRRRRRRRL :=
  ⟨t2RRRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRRR := x2RRRRRRRRR.map (refineCell 2 13 true)
private def x2RRRRRRRRRRL := x2RRRRRRRRRR.map (refineCell 2 14 false)

private def t2RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5)))))))))

private theorem h2RRRRRRRRRRL : Pass 2 x2RRRRRRRRRRL :=
  ⟨t2RRRRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRRRR := x2RRRRRRRRRR.map (refineCell 2 14 true)

private def t2RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 32 9 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 8 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 8 7)) (.move 2 6 7)) (.move 2 6 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 6 7))) (.move 2 6 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.test 5 2 (.test 7 1 (.move 4 8 7) (.test 7 2 (.move 4 8 7) (.move 3 7 7))) (.move 3 7 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 9 9 6))))) (.test 5 1 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 6 8 6))) (.test 5 2 (.test 7 1 (.move 3 7 7) (.test 7 2 (.move 3 7 7) (.move 5 8 6))) (.test 7 1 (.move 32 9 6) (.test 7 2 (.move 32 9 6) (.move 288 9 5))))))))))

private theorem h2RRRRRRRRRRR : Pass 2 x2RRRRRRRRRRR :=
  ⟨t2RRRRRRRRRRR, by decide +kernel⟩

theorem checked20_2 : Covered 20 family20 2 3 :=
  sole (branch 2 4 h2L (branch 2 5 h2RL (branch 2 6 h2RRL (branch 2 7 h2RRRL (branch 2 8 h2RRRRL (branch 2 9 h2RRRRRL (branch 2 10 h2RRRRRRL (branch 2 11 h2RRRRRRRL (branch 2 12 h2RRRRRRRRL (branch 2 13 h2RRRRRRRRRL (branch 2 14 h2RRRRRRRRRRL h2RRRRRRRRRRR)))))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_2
