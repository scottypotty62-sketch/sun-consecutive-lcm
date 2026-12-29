import SunFamily18

/-! # All cases at the anchor site 1 for length 18 -/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x1L := (start family18.fields).map (refineCell 2 4 false)

private def t1L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move ⟨7,3,5,56,70,0⟩ 5))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,1,5,56,70,0⟩ 5)))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,1,5,56,70,0⟩ 5))))))))

private theorem h1L : Pass 1 x1L :=
  ⟨t1L, by decide +kernel⟩
private def x1R := (start family18.fields).map (refineCell 2 4 true)
private def x1RL := x1R.map (refineCell 2 5 false)

private def t1RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move ⟨7,3,5,56,70,0⟩ 5)) (.move ⟨11,4,5,56,70,0⟩ 6)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,3,5,56,70,0⟩ 4))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move ⟨5,2,5,56,70,0⟩ 5)) (.move ⟨11,4,5,56,70,0⟩ 6)) (.move ⟨7,3,5,56,70,0⟩ 5)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,80,79,0⟩ 3) (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 4))))))

private theorem h1RL : Pass 1 x1RL :=
  ⟨t1RL, by decide +kernel⟩
private def x1RR := x1R.map (refineCell 2 5 true)
private def x1RRL := x1RR.map (refineCell 2 6 false)

private def t1RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 7 1 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨7,3,5,56,70,0⟩ 5)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,80,79,0⟩ 3) (.test 7 2 (.move ⟨3,2,6,80,79,0⟩ 3) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6)))))))

private theorem h1RRL : Pass 1 x1RRL :=
  ⟨t1RRL, by decide +kernel⟩
private def x1RRR := x1RR.map (refineCell 2 6 true)
private def x1RRRL := x1RRR.map (refineCell 2 7 false)

private def t1RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 7 1 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨7,3,5,56,70,0⟩ 5)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,80,79,0⟩ 3) (.test 7 2 (.move ⟨3,2,6,80,79,0⟩ 3) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 5 2 (.move ⟨10,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6)))))))

private theorem h1RRRL : Pass 1 x1RRRL :=
  ⟨t1RRRL, by decide +kernel⟩
private def x1RRRR := x1RRR.map (refineCell 2 7 true)
private def x1RRRRL := x1RRRR.map (refineCell 2 8 false)

private def t1RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h1RRRRL : Pass 1 x1RRRRL :=
  ⟨t1RRRRL, by decide +kernel⟩
private def x1RRRRR := x1RRRR.map (refineCell 2 8 true)
private def x1RRRRRL := x1RRRRR.map (refineCell 2 9 false)

private def t1RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h1RRRRRL : Pass 1 x1RRRRRL :=
  ⟨t1RRRRRL, by decide +kernel⟩
private def x1RRRRRR := x1RRRRR.map (refineCell 2 9 true)
private def x1RRRRRRL := x1RRRRRR.map (refineCell 2 10 false)

private def t1RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h1RRRRRRL : Pass 1 x1RRRRRRL :=
  ⟨t1RRRRRRL, by decide +kernel⟩
private def x1RRRRRRR := x1RRRRRR.map (refineCell 2 10 true)
private def x1RRRRRRRL := x1RRRRRRR.map (refineCell 2 11 false)

private def t1RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h1RRRRRRRL : Pass 1 x1RRRRRRRL :=
  ⟨t1RRRRRRRL, by decide +kernel⟩
private def x1RRRRRRRR := x1RRRRRRR.map (refineCell 2 11 true)
private def x1RRRRRRRRL := x1RRRRRRRR.map (refineCell 2 12 false)

private def t1RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h1RRRRRRRRL : Pass 1 x1RRRRRRRRL :=
  ⟨t1RRRRRRRRL, by decide +kernel⟩
private def x1RRRRRRRRR := x1RRRRRRRR.map (refineCell 2 12 true)
private def x1RRRRRRRRRL := x1RRRRRRRRR.map (refineCell 2 13 false)

private def t1RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h1RRRRRRRRRL : Pass 1 x1RRRRRRRRRL :=
  ⟨t1RRRRRRRRRL, by decide +kernel⟩
private def x1RRRRRRRRRR := x1RRRRRRRRR.map (refineCell 2 13 true)
private def x1RRRRRRRRRRL := x1RRRRRRRRRR.map (refineCell 2 14 false)

private def t1RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h1RRRRRRRRRRL : Pass 1 x1RRRRRRRRRRL :=
  ⟨t1RRRRRRRRRRL, by decide +kernel⟩
private def x1RRRRRRRRRRR := x1RRRRRRRRRR.map (refineCell 2 14 true)

private def t1RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 4)) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨2,1,6,80,79,0⟩ 4) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 5))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))))

private theorem h1RRRRRRRRRRR : Pass 1 x1RRRRRRRRRRR :=
  ⟨t1RRRRRRRRRRR, by decide +kernel⟩

theorem checked18_1 : Covered 18 family18 1 2 :=
  sole (branch 2 4 h1L (branch 2 5 h1RL (branch 2 6 h1RRL (branch 2 7 h1RRRL (branch 2 8 h1RRRRL (branch 2 9 h1RRRRRL (branch 2 10 h1RRRRRRL (branch 2 11 h1RRRRRRRL (branch 2 12 h1RRRRRRRRL (branch 2 13 h1RRRRRRRRRL (branch 2 14 h1RRRRRRRRRRL h1RRRRRRRRRRR)))))))))))

end SunAdjust18
#print axioms SunAdjust18.checked18_1
