import SunFamily20

/-! # All cases at the anchor site 17 for length 20 -/
namespace SunAdjust20
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x17L := (start family20.fields).map (refineCell 2 4 false)

private def t17L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 3 12 7)) (.move 3 12 7)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 3 12 7))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move 3 12 7)))))))))

private theorem h17L : Pass 17 x17L :=
  ⟨t17L, by decide +kernel⟩
private def x17R := (start family20.fields).map (refineCell 2 4 true)
private def x17RL := x17R.map (refineCell 2 5 false)

private def t17RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 7 11 6))) (.test 11 2 (.test 13 1 .keep (.move 4 11 7)) (.move 11 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 5 10 6)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 11 6))) (.test 11 2 (.test 13 1 .keep (.move 4 11 7)) (.move 11 10 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 7 10 6)) (.move 2 13 7))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 3 11 7))) (.test 5 2 (.test 7 1 .keep (.move 1 17 8)) (.move 3 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 3 12 7)) (.move 3 12 7)) (.test 11 2 (.test 13 1 (.test 17 1 .keep (.move 2 13 7)) (.move 3 12 7)) (.move 2 13 7))) (.test 7 2 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 13 7)) (.move 3 12 7)) (.move 7 10 6)) (.move 2 13 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 13 7)) (.move 2 12 7)) (.move 5 10 6)) (.move 1 17 8)) (.move 2 13 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 2 13 7))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.move 1 17 8)) (.move 2 13 7))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 2 13 7))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.move 1 17 8)) (.move 2 13 7)))))))

private theorem h17RL : Pass 17 x17RL :=
  ⟨t17RL, by decide +kernel⟩
private def x17RR := x17R.map (refineCell 2 5 true)
private def x17RRL := x17RR.map (refineCell 2 6 false)

private def t17RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 14 7))) (.test 11 2 (.test 13 1 .keep (.move 2 14 7)) (.move 11 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 2 13 7)) (.move 2 13 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 2 13 7))) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move 2 13 7) (.test 11 2 (.move 2 13 7) (.move 3 12 7))) (.test 7 2 (.test 11 1 (.move 2 13 7) (.move 7 10 6)) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.test 11 1 (.move 2 13 7) (.move 5 10 6)) (.test 7 2 (.test 11 1 (.move 2 13 7) (.move 5 10 6)) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 4 12 7))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 4 12 7))) (.move 4 12 7))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 4 12 7))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 4 12 7))) (.move 4 12 7)))))))

private theorem h17RRL : Pass 17 x17RRL :=
  ⟨t17RRL, by decide +kernel⟩
private def x17RRR := x17RR.map (refineCell 2 6 true)
private def x17RRRL := x17RRR.map (refineCell 2 7 false)

private def t17RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.test 11 2 (.test 13 1 .keep (.move 2 14 7)) (.move 11 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 12 10 6) (.test 7 2 (.move 12 10 6) (.move 32 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 9 10 6) (.test 7 2 (.move 9 10 6) (.move 32 10 6)))))))))

private theorem h17RRRL : Pass 17 x17RRRL :=
  ⟨t17RRRL, by decide +kernel⟩
private def x17RRRR := x17RRR.map (refineCell 2 7 true)
private def x17RRRRL := x17RRRR.map (refineCell 2 8 false)

private def t17RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 8 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h17RRRRL : Pass 17 x17RRRRL :=
  ⟨t17RRRRL, by decide +kernel⟩
private def x17RRRRR := x17RRRR.map (refineCell 2 8 true)
private def x17RRRRRL := x17RRRRR.map (refineCell 2 9 false)

private def t17RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 8 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 8 10 6) (.test 7 2 (.move 8 10 6) (.move 32 10 6)))))))))

private theorem h17RRRRRL : Pass 17 x17RRRRRL :=
  ⟨t17RRRRRL, by decide +kernel⟩
private def x17RRRRRR := x17RRRRR.map (refineCell 2 9 true)
private def x17RRRRRRL := x17RRRRRR.map (refineCell 2 10 false)

private def t17RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 64 10 6)))))))))

private theorem h17RRRRRRL : Pass 17 x17RRRRRRL :=
  ⟨t17RRRRRRL, by decide +kernel⟩
private def x17RRRRRRR := x17RRRRRR.map (refineCell 2 10 true)
private def x17RRRRRRRL := x17RRRRRRR.map (refineCell 2 11 false)

private def t17RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h17RRRRRRRL : Pass 17 x17RRRRRRRL :=
  ⟨t17RRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRR := x17RRRRRRR.map (refineCell 2 11 true)
private def x17RRRRRRRRL := x17RRRRRRRR.map (refineCell 2 12 false)

private def t17RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h17RRRRRRRRL : Pass 17 x17RRRRRRRRL :=
  ⟨t17RRRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRRR := x17RRRRRRRR.map (refineCell 2 12 true)
private def x17RRRRRRRRRL := x17RRRRRRRRR.map (refineCell 2 13 false)

private def t17RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h17RRRRRRRRRL : Pass 17 x17RRRRRRRRRL :=
  ⟨t17RRRRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRRRR := x17RRRRRRRRR.map (refineCell 2 13 true)
private def x17RRRRRRRRRRL := x17RRRRRRRRRR.map (refineCell 2 14 false)

private def t17RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5)))))))))

private theorem h17RRRRRRRRRRL : Pass 17 x17RRRRRRRRRRL :=
  ⟨t17RRRRRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRRRRR := x17RRRRRRRRRR.map (refineCell 2 14 true)

private def t17RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 32 10 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 4 11 7))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move 4 11 7)) (.move 2 13 7)) (.move 2 13 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 13 7))) (.move 2 13 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.test 5 2 (.test 7 1 (.move 4 11 7) (.test 7 2 (.move 4 11 7) (.move 3 12 7))) (.move 3 12 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 9 10 6))))) (.test 5 1 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 6 11 6))) (.test 5 2 (.test 7 1 (.move 3 12 7) (.test 7 2 (.move 3 12 7) (.move 5 11 6))) (.test 7 1 (.move 32 10 6) (.test 7 2 (.move 32 10 6) (.move 288 10 5))))))))))

private theorem h17RRRRRRRRRRR : Pass 17 x17RRRRRRRRRRR :=
  ⟨t17RRRRRRRRRRR, by decide +kernel⟩

theorem checked20_17 : Covered 20 family20 17 18 :=
  sole (branch 2 4 h17L (branch 2 5 h17RL (branch 2 6 h17RRL (branch 2 7 h17RRRL (branch 2 8 h17RRRRL (branch 2 9 h17RRRRRL (branch 2 10 h17RRRRRRL (branch 2 11 h17RRRRRRRL (branch 2 12 h17RRRRRRRRL (branch 2 13 h17RRRRRRRRRL (branch 2 14 h17RRRRRRRRRRL h17RRRRRRRRRRR)))))))))))

end SunAdjust20
#print axioms SunAdjust20.checked20_17
