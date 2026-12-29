import SunFamily17B

/-! # All cases at the anchor site 5 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x5L := (start family17.fields).map (refineCell 2 4 false)

private def t5L : Tree := .keep

private theorem h5L : Pass 5 x5L :=
  ⟨t5L, by decide +kernel⟩
private def x5R := (start family17.fields).map (refineCell 2 4 true)
private def x5RL := x5R.map (refineCell 2 5 false)

private def t5RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨5,2,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7))) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 7)) (.move ⟨9,4,5,62,72,0⟩ 6))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨9,4,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨5,1,4,55,70,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 7))))))))))

private theorem h5RL : Pass 5 x5RL :=
  ⟨t5RL, by decide +kernel⟩
private def x5RR := x5R.map (refineCell 2 5 true)
private def x5RRL := x5RR.map (refineCell 2 6 false)

private def t5RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7))) (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,3,5,62,72,0⟩ 7))) (.move ⟨8,5,5,62,72,0⟩ 7)))))))

private theorem h5RRL : Pass 5 x5RRL :=
  ⟨t5RRL, by decide +kernel⟩
private def x5RRR := x5RR.map (refineCell 2 6 true)
private def x5RRRL := x5RRR.map (refineCell 2 7 false)

private def t5RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7))) (.move ⟨16,9,5,62,72,0⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.move ⟨16,9,5,62,72,0⟩ 7))))))))

private theorem h5RRRL : Pass 5 x5RRRL :=
  ⟨t5RRRL, by decide +kernel⟩
private def x5RRRR := x5RRR.map (refineCell 2 7 true)
private def x5RRRRL := x5RRRR.map (refineCell 2 8 false)

private def t5RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨16,9,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨16,9,5,62,72,0⟩ 6))))))))))

private theorem h5RRRRL : Pass 5 x5RRRRL :=
  ⟨t5RRRRL, by decide +kernel⟩
private def x5RRRRR := x5RRRR.map (refineCell 2 8 true)
private def x5RRRRRL := x5RRRRR.map (refineCell 2 9 false)

private def t5RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h5RRRRRL : Pass 5 x5RRRRRL :=
  ⟨t5RRRRRL, by decide +kernel⟩
private def x5RRRRRR := x5RRRRR.map (refineCell 2 9 true)
private def x5RRRRRRL := x5RRRRRR.map (refineCell 2 10 false)

private def t5RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h5RRRRRRL : Pass 5 x5RRRRRRL :=
  ⟨t5RRRRRRL, by decide +kernel⟩
private def x5RRRRRRR := x5RRRRRR.map (refineCell 2 10 true)
private def x5RRRRRRRL := x5RRRRRRR.map (refineCell 2 11 false)

private def t5RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h5RRRRRRRL : Pass 5 x5RRRRRRRL :=
  ⟨t5RRRRRRRL, by decide +kernel⟩
private def x5RRRRRRRR := x5RRRRRRR.map (refineCell 2 11 true)
private def x5RRRRRRRRL := x5RRRRRRRR.map (refineCell 2 12 false)

private def t5RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h5RRRRRRRRL : Pass 5 x5RRRRRRRRL :=
  ⟨t5RRRRRRRRL, by decide +kernel⟩
private def x5RRRRRRRRR := x5RRRRRRRR.map (refineCell 2 12 true)
private def x5RRRRRRRRRL := x5RRRRRRRRR.map (refineCell 2 13 false)

private def t5RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h5RRRRRRRRRL : Pass 5 x5RRRRRRRRRL :=
  ⟨t5RRRRRRRRRL, by decide +kernel⟩
private def x5RRRRRRRRRR := x5RRRRRRRRR.map (refineCell 2 13 true)

private def t5RRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 7)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 7) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h5RRRRRRRRRR : Pass 5 x5RRRRRRRRRR :=
  ⟨t5RRRRRRRRRR, by decide +kernel⟩

theorem checked17_5 : Covered 17 family17 5 6 :=
  sole (branch 2 4 h5L (branch 2 5 h5RL (branch 2 6 h5RRL (branch 2 7 h5RRRL (branch 2 8 h5RRRRL (branch 2 9 h5RRRRRL (branch 2 10 h5RRRRRRL (branch 2 11 h5RRRRRRRL (branch 2 12 h5RRRRRRRRL (branch 2 13 h5RRRRRRRRRL h5RRRRRRRRRR))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_5
