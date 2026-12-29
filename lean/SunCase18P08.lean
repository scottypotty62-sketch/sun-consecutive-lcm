import SunFamily18

/-! # All cases at the anchor site 8 for length 18 -/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x8L := (start family18.fields).map (refineCell 2 4 false)

private def t8L : Tree := .keep

private theorem h8L : Pass 8 x8L :=
  ⟨t8L, by decide +kernel⟩
private def x8R := (start family18.fields).map (refineCell 2 4 true)
private def x8RL := x8R.map (refineCell 2 5 false)

private def t8RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨8,3,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨8,3,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨9,2,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨8,3,5,56,70,0⟩ 8)))))))

private theorem h8RL : Pass 8 x8RL :=
  ⟨t8RL, by decide +kernel⟩
private def x8RR := x8R.map (refineCell 2 5 true)
private def x8RRL := x8RR.map (refineCell 2 6 false)

private def t8RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨6,1,4,52,67,268435456⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨5,1,4,52,67,0⟩ 8))) (.move ⟨8,3,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨6,1,4,52,67,268435456⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨5,1,4,52,67,0⟩ 8))) (.move ⟨8,3,5,56,70,0⟩ 8)))))))

private theorem h8RRL : Pass 8 x8RRL :=
  ⟨t8RRL, by decide +kernel⟩
private def x8RRR := x8RR.map (refineCell 2 6 true)
private def x8RRRL := x8RRR.map (refineCell 2 7 false)

private def t8RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨8,3,5,56,70,0⟩ 8))))))))

private theorem h8RRRL : Pass 8 x8RRRL :=
  ⟨t8RRRL, by decide +kernel⟩
private def x8RRRR := x8RRR.map (refineCell 2 7 true)
private def x8RRRRL := x8RRRR.map (refineCell 2 8 false)

private def t8RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h8RRRRL : Pass 8 x8RRRRL :=
  ⟨t8RRRRL, by decide +kernel⟩
private def x8RRRRR := x8RRRR.map (refineCell 2 8 true)
private def x8RRRRRL := x8RRRRR.map (refineCell 2 9 false)

private def t8RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h8RRRRRL : Pass 8 x8RRRRRL :=
  ⟨t8RRRRRL, by decide +kernel⟩
private def x8RRRRRR := x8RRRRR.map (refineCell 2 9 true)
private def x8RRRRRRL := x8RRRRRR.map (refineCell 2 10 false)

private def t8RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h8RRRRRRL : Pass 8 x8RRRRRRL :=
  ⟨t8RRRRRRL, by decide +kernel⟩
private def x8RRRRRRR := x8RRRRRR.map (refineCell 2 10 true)
private def x8RRRRRRRL := x8RRRRRRR.map (refineCell 2 11 false)

private def t8RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h8RRRRRRRL : Pass 8 x8RRRRRRRL :=
  ⟨t8RRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRR := x8RRRRRRR.map (refineCell 2 11 true)
private def x8RRRRRRRRL := x8RRRRRRRR.map (refineCell 2 12 false)

private def t8RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h8RRRRRRRRL : Pass 8 x8RRRRRRRRL :=
  ⟨t8RRRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRRR := x8RRRRRRRR.map (refineCell 2 12 true)
private def x8RRRRRRRRRL := x8RRRRRRRRR.map (refineCell 2 13 false)

private def t8RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h8RRRRRRRRRL : Pass 8 x8RRRRRRRRRL :=
  ⟨t8RRRRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRRRR := x8RRRRRRRRR.map (refineCell 2 13 true)
private def x8RRRRRRRRRRL := x8RRRRRRRRRR.map (refineCell 2 14 false)

private def t8RRRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h8RRRRRRRRRRL : Pass 8 x8RRRRRRRRRRL :=
  ⟨t8RRRRRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRRRRR := x8RRRRRRRRRR.map (refineCell 2 14 true)

private def t8RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 8))) (.move ⟨3,1,5,56,70,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.move ⟨9,4,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 8))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))))

private theorem h8RRRRRRRRRRR : Pass 8 x8RRRRRRRRRRR :=
  ⟨t8RRRRRRRRRRR, by decide +kernel⟩

theorem checked18_8 : Covered 18 family18 8 9 :=
  sole (branch 2 4 h8L (branch 2 5 h8RL (branch 2 6 h8RRL (branch 2 7 h8RRRL (branch 2 8 h8RRRRL (branch 2 9 h8RRRRRL (branch 2 10 h8RRRRRRL (branch 2 11 h8RRRRRRRL (branch 2 12 h8RRRRRRRRL (branch 2 13 h8RRRRRRRRRL (branch 2 14 h8RRRRRRRRRRL h8RRRRRRRRRRR)))))))))))

end SunAdjust18
#print axioms SunAdjust18.checked18_8
