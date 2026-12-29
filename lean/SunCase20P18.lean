import SunFamily20

/-! # All cases at the anchor site 18 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x18L := (start family20.fields).map (refineCell 2 4 false)

private def t18L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.test 13 1 .keep (.move 7 11 6)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 3 12 7))))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 6))) (.test 7 2 (.test 11 1 .keep (.test 11 2 .keep (.move 3 13 7))) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 5 11 6)) (.move 3 12 7)) (.move 3 12 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 12 7)))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 6))) (.test 7 2 (.test 11 1 .keep (.move 3 13 7)) (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 12 7)) (.move 3 12 7)) (.move 3 12 7)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.test 11 2 .keep (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move 3 12 7)))) (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 6))) (.test 7 2 (.test 11 1 .keep (.move 3 13 7)) (.move 9 10 6)))))))))

private theorem h18L : Pass 18 x18L :=
  ⟨t18L, by decide +kernel⟩
private def x18R := (start family20.fields).map (refineCell 2 4 true)
private def x18RL := x18R.map (refineCell 2 5 false)

private def t18RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 2 14 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 2 14 7))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 2 14 7)))))))

private theorem h18RL : Pass 18 x18RL :=
  ⟨t18RL, by decide +kernel⟩
private def x18RR := x18R.map (refineCell 2 5 true)
private def x18RRL := x18RR.map (refineCell 2 6 false)

private def t18RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 14 7))) (.test 11 2 (.test 13 1 .keep (.move 2 14 7)) (.move 11 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 2 13 7)) (.move 2 13 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.test 7 2 (.move 2 13 7) (.test 11 1 (.move 2 14 7) (.move 4 12 7)))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 7 1 (.move 2 14 7) (.move 3 12 7)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 4 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 4 12 7))) (.move 4 12 7))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 4 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 4 12 7))) (.move 4 12 7)))))))

private theorem h18RRL : Pass 18 x18RRL :=
  ⟨t18RRL, by decide +kernel⟩
private def x18RRR := x18RR.map (refineCell 2 6 true)
private def x18RRRL := x18RRR.map (refineCell 2 7 false)

private def t18RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.test 11 2 (.test 13 1 .keep (.move 2 14 7)) (.move 11 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 12 10 6) (.test 7 2 (.move 12 10 6) (.move 32 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 9 10 6) (.test 7 2 (.move 9 10 6) (.move 32 10 6)))))))))

private theorem h18RRRL : Pass 18 x18RRRL :=
  ⟨t18RRRL, by decide +kernel⟩
private def x18RRRR := x18RRR.map (refineCell 2 7 true)
private def x18RRRRL := x18RRRR.map (refineCell 2 8 false)

private def t18RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 8 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h18RRRRL : Pass 18 x18RRRRL :=
  ⟨t18RRRRL, by decide +kernel⟩
private def x18RRRRR := x18RRRR.map (refineCell 2 8 true)
private def x18RRRRRL := x18RRRRR.map (refineCell 2 9 false)

private def t18RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 8 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h18RRRRRL : Pass 18 x18RRRRRL :=
  ⟨t18RRRRRL, by decide +kernel⟩
private def x18RRRRRR := x18RRRRR.map (refineCell 2 9 true)
private def x18RRRRRRL := x18RRRRRR.map (refineCell 2 10 false)

private def t18RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 64 10 6)))))))))

private theorem h18RRRRRRL : Pass 18 x18RRRRRRL :=
  ⟨t18RRRRRRL, by decide +kernel⟩
private def x18RRRRRRR := x18RRRRRR.map (refineCell 2 10 true)
private def x18RRRRRRRL := x18RRRRRRR.map (refineCell 2 11 false)

private def t18RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h18RRRRRRRL : Pass 18 x18RRRRRRRL :=
  ⟨t18RRRRRRRL, by decide +kernel⟩
private def x18RRRRRRRR := x18RRRRRRR.map (refineCell 2 11 true)
private def x18RRRRRRRRL := x18RRRRRRRR.map (refineCell 2 12 false)

private def t18RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h18RRRRRRRRL : Pass 18 x18RRRRRRRRL :=
  ⟨t18RRRRRRRRL, by decide +kernel⟩
private def x18RRRRRRRRR := x18RRRRRRRR.map (refineCell 2 12 true)
private def x18RRRRRRRRRL := x18RRRRRRRRR.map (refineCell 2 13 false)

private def t18RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h18RRRRRRRRRL : Pass 18 x18RRRRRRRRRL :=
  ⟨t18RRRRRRRRRL, by decide +kernel⟩
private def x18RRRRRRRRRR := x18RRRRRRRRR.map (refineCell 2 13 true)
private def x18RRRRRRRRRRL := x18RRRRRRRRRR.map (refineCell 2 14 false)

private def t18RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h18RRRRRRRRRRL : Pass 18 x18RRRRRRRRRRL :=
  ⟨t18RRRRRRRRRRL, by decide +kernel⟩
private def x18RRRRRRRRRRR := x18RRRRRRRRRR.map (refineCell 2 14 true)

private def t18RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 12 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 2 14 7)) (.move 2 14 7)) (.move 4 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 14 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 2 14 7) (.test 7 2 (.move 2 14 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))))

private theorem h18RRRRRRRRRRR : Pass 18 x18RRRRRRRRRRR :=
  ⟨t18RRRRRRRRRRR, by decide +kernel⟩

theorem checked20_18 : Covered 20 family20 18 19 :=
  sole (branch 2 4 h18L (branch 2 5 h18RL (branch 2 6 h18RRL (branch 2 7 h18RRRL (branch 2 8 h18RRRRL (branch 2 9 h18RRRRRL (branch 2 10 h18RRRRRRL (branch 2 11 h18RRRRRRRL (branch 2 12 h18RRRRRRRRL (branch 2 13 h18RRRRRRRRRL (branch 2 14 h18RRRRRRRRRRL h18RRRRRRRRRRR)))))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_18
