import SunFamily17B

/-! # All cases at the anchor site 2 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x2L := (start family17.fields).map (refineCell 2 4 false)

private def t2L : Tree := .keep

private theorem h2L : Pass 2 x2L :=
  ⟨t2L, by decide +kernel⟩
private def x2R := (start family17.fields).map (refineCell 2 4 true)
private def x2RL := x2R.map (refineCell 2 5 false)

private def t2RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨8,3,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨2,1,5,62,72,0⟩ 4))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨2,1,5,62,72,0⟩ 4))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨9,4,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨9,4,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 4))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 6) (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 6) (.move ⟨8,5,5,62,72,0⟩ 4)) (.move ⟨2,1,5,62,72,0⟩ 5))))))))

private theorem h2RL : Pass 2 x2RL :=
  ⟨t2RL, by decide +kernel⟩
private def x2RR := x2R.map (refineCell 2 5 true)
private def x2RRL := x2RR.map (refineCell 2 6 false)

private def t2RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,5,5,62,72,0⟩ 3))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,5,5,62,72,0⟩ 5)) (.move ⟨8,3,5,62,72,0⟩ 7))))))))

private theorem h2RRL : Pass 2 x2RRL :=
  ⟨t2RRL, by decide +kernel⟩
private def x2RRR := x2RR.map (refineCell 2 6 true)
private def x2RRRL := x2RRR.map (refineCell 2 7 false)

private def t2RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,5,5,62,72,0⟩ 4))) (.move ⟨8,5,5,62,72,0⟩ 4)))))))

private theorem h2RRRL : Pass 2 x2RRRL :=
  ⟨t2RRRL, by decide +kernel⟩
private def x2RRRR := x2RRR.map (refineCell 2 7 true)
private def x2RRRRL := x2RRRR.map (refineCell 2 8 false)

private def t2RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨16,9,5,62,72,0⟩ 5))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.move ⟨16,9,5,62,72,0⟩ 5))))))))

private theorem h2RRRRL : Pass 2 x2RRRRL :=
  ⟨t2RRRRL, by decide +kernel⟩
private def x2RRRRR := x2RRRR.map (refineCell 2 8 true)
private def x2RRRRRL := x2RRRRR.map (refineCell 2 9 false)

private def t2RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h2RRRRRL : Pass 2 x2RRRRRL :=
  ⟨t2RRRRRL, by decide +kernel⟩
private def x2RRRRRR := x2RRRRR.map (refineCell 2 9 true)
private def x2RRRRRRL := x2RRRRRR.map (refineCell 2 10 false)

private def t2RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h2RRRRRRL : Pass 2 x2RRRRRRL :=
  ⟨t2RRRRRRL, by decide +kernel⟩
private def x2RRRRRRR := x2RRRRRR.map (refineCell 2 10 true)
private def x2RRRRRRRL := x2RRRRRRR.map (refineCell 2 11 false)

private def t2RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h2RRRRRRRL : Pass 2 x2RRRRRRRL :=
  ⟨t2RRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRR := x2RRRRRRR.map (refineCell 2 11 true)
private def x2RRRRRRRRL := x2RRRRRRRR.map (refineCell 2 12 false)

private def t2RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h2RRRRRRRRL : Pass 2 x2RRRRRRRRL :=
  ⟨t2RRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRR := x2RRRRRRRR.map (refineCell 2 12 true)
private def x2RRRRRRRRRL := x2RRRRRRRRR.map (refineCell 2 13 false)

private def t2RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h2RRRRRRRRRL : Pass 2 x2RRRRRRRRRL :=
  ⟨t2RRRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRRR := x2RRRRRRRRR.map (refineCell 2 13 true)

private def t2RRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 6))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h2RRRRRRRRRR : Pass 2 x2RRRRRRRRRR :=
  ⟨t2RRRRRRRRRR, by decide +kernel⟩

theorem checked17_2 : Covered 17 family17 2 3 :=
  sole (branch 2 4 h2L (branch 2 5 h2RL (branch 2 6 h2RRL (branch 2 7 h2RRRL (branch 2 8 h2RRRRL (branch 2 9 h2RRRRRL (branch 2 10 h2RRRRRRL (branch 2 11 h2RRRRRRRL (branch 2 12 h2RRRRRRRRL (branch 2 13 h2RRRRRRRRRL h2RRRRRRRRRR))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_2
