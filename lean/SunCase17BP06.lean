import SunFamily17B

/-! # All cases at the anchor site 6 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x6L := (start family17.fields).map (refineCell 2 4 false)

private def t6L : Tree := .keep

private theorem h6L : Pass 6 x6L :=
  ⟨t6L, by decide +kernel⟩
private def x6R := (start family17.fields).map (refineCell 2 4 true)
private def x6RL := x6R.map (refineCell 2 5 false)

private def t6RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.test 11 1 (.move ⟨7,9,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 7)) (.move ⟨8,5,5,62,72,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.test 11 1 (.move ⟨7,9,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨9,4,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨5,1,4,55,70,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7))))))))))

private theorem h6RL : Pass 6 x6RL :=
  ⟨t6RL, by decide +kernel⟩
private def x6RR := x6R.map (refineCell 2 5 true)
private def x6RRL := x6RR.map (refineCell 2 6 false)

private def t6RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 7))) (.move ⟨8,5,5,62,72,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,3,5,62,72,0⟩ 7))) (.move ⟨8,5,5,62,72,0⟩ 7)))))))

private theorem h6RRL : Pass 6 x6RRL :=
  ⟨t6RRL, by decide +kernel⟩
private def x6RRR := x6RR.map (refineCell 2 6 true)
private def x6RRRL := x6RRR.map (refineCell 2 7 false)

private def t6RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨9,4,5,62,72,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7))) (.move ⟨16,9,5,62,72,0⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 7)) (.move ⟨16,9,5,62,72,0⟩ 7))))))))

private theorem h6RRRL : Pass 6 x6RRRL :=
  ⟨t6RRRL, by decide +kernel⟩
private def x6RRRR := x6RRR.map (refineCell 2 7 true)
private def x6RRRRL := x6RRRR.map (refineCell 2 8 false)

private def t6RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨16,9,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨16,9,5,62,72,0⟩ 7))))))))))

private theorem h6RRRRL : Pass 6 x6RRRRL :=
  ⟨t6RRRRL, by decide +kernel⟩
private def x6RRRRR := x6RRRR.map (refineCell 2 8 true)
private def x6RRRRRL := x6RRRRR.map (refineCell 2 9 false)

private def t6RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h6RRRRRL : Pass 6 x6RRRRRL :=
  ⟨t6RRRRRL, by decide +kernel⟩
private def x6RRRRRR := x6RRRRR.map (refineCell 2 9 true)
private def x6RRRRRRL := x6RRRRRR.map (refineCell 2 10 false)

private def t6RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h6RRRRRRL : Pass 6 x6RRRRRRL :=
  ⟨t6RRRRRRL, by decide +kernel⟩
private def x6RRRRRRR := x6RRRRRR.map (refineCell 2 10 true)
private def x6RRRRRRRL := x6RRRRRRR.map (refineCell 2 11 false)

private def t6RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h6RRRRRRRL : Pass 6 x6RRRRRRRL :=
  ⟨t6RRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRR := x6RRRRRRR.map (refineCell 2 11 true)
private def x6RRRRRRRRL := x6RRRRRRRR.map (refineCell 2 12 false)

private def t6RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h6RRRRRRRRL : Pass 6 x6RRRRRRRRL :=
  ⟨t6RRRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRRR := x6RRRRRRRR.map (refineCell 2 12 true)
private def x6RRRRRRRRRL := x6RRRRRRRRR.map (refineCell 2 13 false)

private def t6RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h6RRRRRRRRRL : Pass 6 x6RRRRRRRRRL :=
  ⟨t6RRRRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRRRR := x6RRRRRRRRR.map (refineCell 2 13 true)

private def t6RRRRRRRRRR : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h6RRRRRRRRRR : Pass 6 x6RRRRRRRRRR :=
  ⟨t6RRRRRRRRRR, by decide +kernel⟩

theorem checked17_6 : Covered 17 family17 6 7 :=
  sole (branch 2 4 h6L (branch 2 5 h6RL (branch 2 6 h6RRL (branch 2 7 h6RRRL (branch 2 8 h6RRRRL (branch 2 9 h6RRRRRL (branch 2 10 h6RRRRRRL (branch 2 11 h6RRRRRRRL (branch 2 12 h6RRRRRRRRL (branch 2 13 h6RRRRRRRRRL h6RRRRRRRRRR))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_6
