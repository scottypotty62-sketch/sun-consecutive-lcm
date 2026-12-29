import SunFamily18

/-! # All cases at the anchor site 9 for length 18 -/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x9L := (start family18.fields).map (refineCell 2 4 false)

private def t9L : Tree := .keep

private theorem h9L : Pass 9 x9L :=
  ⟨t9L, by decide +kernel⟩
private def x9R := (start family18.fields).map (refineCell 2 4 true)
private def x9RL := x9R.map (refineCell 2 5 false)

private def t9RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨7,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 9) (.move ⟨8,3,5,56,70,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨8,3,5,56,70,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 9) (.move ⟨9,2,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨8,3,5,56,70,0⟩ 8)))))))

private theorem h9RL : Pass 9 x9RL :=
  ⟨t9RL, by decide +kernel⟩
private def x9RR := x9R.map (refineCell 2 5 true)
private def x9RRL := x9RR.map (refineCell 2 6 false)

private def t9RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨6,1,4,52,67,268435456⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨5,1,4,52,67,0⟩ 9))) (.move ⟨8,3,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨6,1,4,52,67,268435456⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨5,1,4,52,67,0⟩ 9))) (.move ⟨8,3,5,56,70,0⟩ 9)))))))

private theorem h9RRL : Pass 9 x9RRL :=
  ⟨t9RRL, by decide +kernel⟩
private def x9RRR := x9RR.map (refineCell 2 6 true)
private def x9RRRL := x9RRR.map (refineCell 2 7 false)

private def t9RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨8,3,5,56,70,0⟩ 9))))))))

private theorem h9RRRL : Pass 9 x9RRRL :=
  ⟨t9RRRL, by decide +kernel⟩
private def x9RRRR := x9RRR.map (refineCell 2 7 true)
private def x9RRRRL := x9RRRR.map (refineCell 2 8 false)

private def t9RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h9RRRRL : Pass 9 x9RRRRL :=
  ⟨t9RRRRL, by decide +kernel⟩
private def x9RRRRR := x9RRRR.map (refineCell 2 8 true)
private def x9RRRRRL := x9RRRRR.map (refineCell 2 9 false)

private def t9RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h9RRRRRL : Pass 9 x9RRRRRL :=
  ⟨t9RRRRRL, by decide +kernel⟩
private def x9RRRRRR := x9RRRRR.map (refineCell 2 9 true)
private def x9RRRRRRL := x9RRRRRR.map (refineCell 2 10 false)

private def t9RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h9RRRRRRL : Pass 9 x9RRRRRRL :=
  ⟨t9RRRRRRL, by decide +kernel⟩
private def x9RRRRRRR := x9RRRRRR.map (refineCell 2 10 true)
private def x9RRRRRRRL := x9RRRRRRR.map (refineCell 2 11 false)

private def t9RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h9RRRRRRRL : Pass 9 x9RRRRRRRL :=
  ⟨t9RRRRRRRL, by decide +kernel⟩
private def x9RRRRRRRR := x9RRRRRRR.map (refineCell 2 11 true)
private def x9RRRRRRRRL := x9RRRRRRRR.map (refineCell 2 12 false)

private def t9RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h9RRRRRRRRL : Pass 9 x9RRRRRRRRL :=
  ⟨t9RRRRRRRRL, by decide +kernel⟩
private def x9RRRRRRRRR := x9RRRRRRRR.map (refineCell 2 12 true)
private def x9RRRRRRRRRL := x9RRRRRRRRR.map (refineCell 2 13 false)

private def t9RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h9RRRRRRRRRL : Pass 9 x9RRRRRRRRRL :=
  ⟨t9RRRRRRRRRL, by decide +kernel⟩
private def x9RRRRRRRRRR := x9RRRRRRRRR.map (refineCell 2 13 true)
private def x9RRRRRRRRRRL := x9RRRRRRRRRR.map (refineCell 2 14 false)

private def t9RRRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h9RRRRRRRRRRL : Pass 9 x9RRRRRRRRRRL :=
  ⟨t9RRRRRRRRRRL, by decide +kernel⟩
private def x9RRRRRRRRRRR := x9RRRRRRRRRR.map (refineCell 2 14 true)

private def t9RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 8)) (.move ⟨2,1,6,80,79,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨3,1,5,56,70,0⟩ 9))) (.move ⟨3,1,5,56,70,0⟩ 9))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.move ⟨9,4,5,56,70,0⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 8) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨5,3,5,56,70,0⟩ 9) (.test 7 2 (.move ⟨5,3,5,56,70,0⟩ 9) (.move ⟨4,1,4,52,67,0⟩ 9))) (.test 7 1 (.move ⟨3,1,5,56,70,0⟩ 8) (.test 7 2 (.move ⟨3,1,5,56,70,0⟩ 8) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))))

private theorem h9RRRRRRRRRRR : Pass 9 x9RRRRRRRRRRR :=
  ⟨t9RRRRRRRRRRR, by decide +kernel⟩

theorem checked18_9 : Covered 18 family18 9 10 :=
  sole (branch 2 4 h9L (branch 2 5 h9RL (branch 2 6 h9RRL (branch 2 7 h9RRRL (branch 2 8 h9RRRRL (branch 2 9 h9RRRRRL (branch 2 10 h9RRRRRRL (branch 2 11 h9RRRRRRRL (branch 2 12 h9RRRRRRRRL (branch 2 13 h9RRRRRRRRRL (branch 2 14 h9RRRRRRRRRRL h9RRRRRRRRRRR)))))))))))

end SunAdjust18
#print axioms SunAdjust18.checked18_9
