import SunFamily18

/-! # All cases at the anchor site 17 for length 18 -/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x17L := (start family18.fields).map (refineCell 2 4 false)

private def t17L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move ⟨7,3,5,56,70,0⟩ 12))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,1,5,56,70,0⟩ 11)))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,1,5,56,70,0⟩ 11))))))))

private theorem h17L : Pass 17 x17L :=
  ⟨t17L, by decide +kernel⟩
private def x17R := (start family18.fields).map (refineCell 2 4 true)
private def x17RL := x17R.map (refineCell 2 5 false)

private def t17RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 3 5 (.test 5 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12))))))

private theorem h17RL : Pass 17 x17RL :=
  ⟨t17RL, by decide +kernel⟩
private def x17RR := x17R.map (refineCell 2 5 true)
private def x17RRL := x17RR.map (refineCell 2 6 false)

private def t17RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 7 1 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨7,3,5,56,70,0⟩ 11)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨11,4,5,56,70,0⟩ 11)) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨8,3,5,56,70,0⟩ 10))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨8,3,5,56,70,0⟩ 10)))))))

private theorem h17RRL : Pass 17 x17RRL :=
  ⟨t17RRL, by decide +kernel⟩
private def x17RRR := x17RR.map (refineCell 2 6 true)
private def x17RRRL := x17RRR.map (refineCell 2 7 false)

private def t17RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 7 1 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨7,3,5,56,70,0⟩ 11)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨4,1,4,52,67,0⟩ 9)) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨8,3,5,56,70,0⟩ 12))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨8,3,5,56,70,0⟩ 12)))))))

private theorem h17RRRL : Pass 17 x17RRRL :=
  ⟨t17RRRL, by decide +kernel⟩
private def x17RRRR := x17RRR.map (refineCell 2 7 true)
private def x17RRRRL := x17RRRR.map (refineCell 2 8 false)

private def t17RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h17RRRRL : Pass 17 x17RRRRL :=
  ⟨t17RRRRL, by decide +kernel⟩
private def x17RRRRR := x17RRRR.map (refineCell 2 8 true)
private def x17RRRRRL := x17RRRRR.map (refineCell 2 9 false)

private def t17RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h17RRRRRL : Pass 17 x17RRRRRL :=
  ⟨t17RRRRRL, by decide +kernel⟩
private def x17RRRRRR := x17RRRRR.map (refineCell 2 9 true)
private def x17RRRRRRL := x17RRRRRR.map (refineCell 2 10 false)

private def t17RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h17RRRRRRL : Pass 17 x17RRRRRRL :=
  ⟨t17RRRRRRL, by decide +kernel⟩
private def x17RRRRRRR := x17RRRRRR.map (refineCell 2 10 true)
private def x17RRRRRRRL := x17RRRRRRR.map (refineCell 2 11 false)

private def t17RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h17RRRRRRRL : Pass 17 x17RRRRRRRL :=
  ⟨t17RRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRR := x17RRRRRRR.map (refineCell 2 11 true)
private def x17RRRRRRRRL := x17RRRRRRRR.map (refineCell 2 12 false)

private def t17RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h17RRRRRRRRL : Pass 17 x17RRRRRRRRL :=
  ⟨t17RRRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRRR := x17RRRRRRRR.map (refineCell 2 12 true)
private def x17RRRRRRRRRL := x17RRRRRRRRR.map (refineCell 2 13 false)

private def t17RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h17RRRRRRRRRL : Pass 17 x17RRRRRRRRRL :=
  ⟨t17RRRRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRRRR := x17RRRRRRRRR.map (refineCell 2 13 true)
private def x17RRRRRRRRRRL := x17RRRRRRRRRR.map (refineCell 2 14 false)

private def t17RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h17RRRRRRRRRRL : Pass 17 x17RRRRRRRRRRL :=
  ⟨t17RRRRRRRRRRL, by decide +kernel⟩
private def x17RRRRRRRRRRR := x17RRRRRRRRRR.map (refineCell 2 14 true)

private def t17RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.move ⟨8,3,5,56,70,0⟩ 11))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 12)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 12) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,56,70,0⟩ 11) (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 11) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 10) (.move ⟨3,1,5,56,70,0⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.move ⟨9,4,5,56,70,0⟩ 11))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 10) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 9) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 9) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))))

private theorem h17RRRRRRRRRRR : Pass 17 x17RRRRRRRRRRR :=
  ⟨t17RRRRRRRRRRR, by decide +kernel⟩

theorem checked18_17 : Covered 18 family18 17 18 :=
  sole (branch 2 4 h17L (branch 2 5 h17RL (branch 2 6 h17RRL (branch 2 7 h17RRRL (branch 2 8 h17RRRRL (branch 2 9 h17RRRRRL (branch 2 10 h17RRRRRRL (branch 2 11 h17RRRRRRRL (branch 2 12 h17RRRRRRRRL (branch 2 13 h17RRRRRRRRRL (branch 2 14 h17RRRRRRRRRRL h17RRRRRRRRRRR)))))))))))

end SunAdjust18
#print axioms SunAdjust18.checked18_17
