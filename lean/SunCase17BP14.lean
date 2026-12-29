import SunFamily17B

/-! # All cases at the anchor site 14 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x14L := (start family17.fields).map (refineCell 2 4 false)

private def t14L : Tree := .keep

private theorem h14L : Pass 14 x14L :=
  ⟨t14L, by decide +kernel⟩
private def x14R := (start family17.fields).map (refineCell 2 4 true)
private def x14RL := x14R.map (refineCell 2 5 false)

private def t14RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 10))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨8,3,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨2,1,5,62,72,0⟩ 12))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨2,1,5,62,72,0⟩ 12))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨9,4,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨9,4,5,62,72,0⟩ 11) (.move ⟨2,1,5,62,72,0⟩ 12))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 10) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 10) (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 10) (.move ⟨8,5,5,62,72,0⟩ 12)) (.move ⟨2,1,5,62,72,0⟩ 11))))))))

private theorem h14RL : Pass 14 x14RL :=
  ⟨t14RL, by decide +kernel⟩
private def x14RR := x14R.map (refineCell 2 5 true)
private def x14RRL := x14RR.map (refineCell 2 6 false)

private def t14RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 10))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,5,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,5,5,62,72,0⟩ 11)) (.move ⟨8,3,5,62,72,0⟩ 9))))))))

private theorem h14RRL : Pass 14 x14RRL :=
  ⟨t14RRL, by decide +kernel⟩
private def x14RRR := x14RR.map (refineCell 2 6 true)
private def x14RRRL := x14RRR.map (refineCell 2 7 false)

private def t14RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 10))))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,5,5,62,72,0⟩ 12))) (.move ⟨8,5,5,62,72,0⟩ 12)))))))

private theorem h14RRRL : Pass 14 x14RRRL :=
  ⟨t14RRRL, by decide +kernel⟩
private def x14RRRR := x14RRR.map (refineCell 2 7 true)
private def x14RRRRL := x14RRRR.map (refineCell 2 8 false)

private def t14RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨16,9,5,62,72,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.move ⟨16,9,5,62,72,0⟩ 11))))))))

private theorem h14RRRRL : Pass 14 x14RRRRL :=
  ⟨t14RRRRL, by decide +kernel⟩
private def x14RRRRR := x14RRRR.map (refineCell 2 8 true)
private def x14RRRRRL := x14RRRRR.map (refineCell 2 9 false)

private def t14RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h14RRRRRL : Pass 14 x14RRRRRL :=
  ⟨t14RRRRRL, by decide +kernel⟩
private def x14RRRRRR := x14RRRRR.map (refineCell 2 9 true)
private def x14RRRRRRL := x14RRRRRR.map (refineCell 2 10 false)

private def t14RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h14RRRRRRL : Pass 14 x14RRRRRRL :=
  ⟨t14RRRRRRL, by decide +kernel⟩
private def x14RRRRRRR := x14RRRRRR.map (refineCell 2 10 true)
private def x14RRRRRRRL := x14RRRRRRR.map (refineCell 2 11 false)

private def t14RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h14RRRRRRRL : Pass 14 x14RRRRRRRL :=
  ⟨t14RRRRRRRL, by decide +kernel⟩
private def x14RRRRRRRR := x14RRRRRRR.map (refineCell 2 11 true)
private def x14RRRRRRRRL := x14RRRRRRRR.map (refineCell 2 12 false)

private def t14RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h14RRRRRRRRL : Pass 14 x14RRRRRRRRL :=
  ⟨t14RRRRRRRRL, by decide +kernel⟩
private def x14RRRRRRRRR := x14RRRRRRRR.map (refineCell 2 12 true)
private def x14RRRRRRRRRL := x14RRRRRRRRR.map (refineCell 2 13 false)

private def t14RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h14RRRRRRRRRL : Pass 14 x14RRRRRRRRRL :=
  ⟨t14RRRRRRRRRL, by decide +kernel⟩
private def x14RRRRRRRRRR := x14RRRRRRRRR.map (refineCell 2 13 true)

private def t14RRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 10))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨9,4,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 10)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h14RRRRRRRRRR : Pass 14 x14RRRRRRRRRR :=
  ⟨t14RRRRRRRRRR, by decide +kernel⟩

theorem checked17_14 : Covered 17 family17 14 15 :=
  sole (branch 2 4 h14L (branch 2 5 h14RL (branch 2 6 h14RRL (branch 2 7 h14RRRL (branch 2 8 h14RRRRL (branch 2 9 h14RRRRRL (branch 2 10 h14RRRRRRL (branch 2 11 h14RRRRRRRL (branch 2 12 h14RRRRRRRRL (branch 2 13 h14RRRRRRRRRL h14RRRRRRRRRR))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_14
