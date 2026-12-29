import SunFamily17B

/-! # All cases at the anchor site 11 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x11L := (start family17.fields).map (refineCell 2 4 false)

private def t11L : Tree := .keep

private theorem h11L : Pass 11 x11L :=
  ⟨t11L, by decide +kernel⟩
private def x11R := (start family17.fields).map (refineCell 2 4 true)
private def x11RL := x11R.map (refineCell 2 5 false)

private def t11RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨5,2,5,62,72,0⟩ 9)) (.move ⟨5,2,5,62,72,0⟩ 9))) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 9)) (.move ⟨9,4,5,62,72,0⟩ 10))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 9)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨9,4,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 9) (.move ⟨8,5,5,62,72,0⟩ 9))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 9)) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 9) (.move ⟨2,1,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨5,1,4,55,70,0⟩ 9) (.move ⟨2,1,5,62,72,0⟩ 10))))))))))

private theorem h11RL : Pass 11 x11RL :=
  ⟨t11RL, by decide +kernel⟩
private def x11RR := x11R.map (refineCell 2 5 true)
private def x11RRL := x11RR.map (refineCell 2 6 false)

private def t11RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10))) (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,3,5,62,72,0⟩ 9))) (.move ⟨8,5,5,62,72,0⟩ 9)))))))

private theorem h11RRL : Pass 11 x11RRL :=
  ⟨t11RRL, by decide +kernel⟩
private def x11RRR := x11RR.map (refineCell 2 6 true)
private def x11RRRL := x11RRR.map (refineCell 2 7 false)

private def t11RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10))) (.move ⟨16,9,5,62,72,0⟩ 9))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,5,5,62,72,0⟩ 10))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.move ⟨16,9,5,62,72,0⟩ 9))))))))

private theorem h11RRRL : Pass 11 x11RRRL :=
  ⟨t11RRRL, by decide +kernel⟩
private def x11RRRR := x11RRR.map (refineCell 2 7 true)
private def x11RRRRL := x11RRRR.map (refineCell 2 8 false)

private def t11RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨16,9,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨16,9,5,62,72,0⟩ 10))))))))))

private theorem h11RRRRL : Pass 11 x11RRRRL :=
  ⟨t11RRRRL, by decide +kernel⟩
private def x11RRRRR := x11RRRR.map (refineCell 2 8 true)
private def x11RRRRRL := x11RRRRR.map (refineCell 2 9 false)

private def t11RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h11RRRRRL : Pass 11 x11RRRRRL :=
  ⟨t11RRRRRL, by decide +kernel⟩
private def x11RRRRRR := x11RRRRR.map (refineCell 2 9 true)
private def x11RRRRRRL := x11RRRRRR.map (refineCell 2 10 false)

private def t11RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h11RRRRRRL : Pass 11 x11RRRRRRL :=
  ⟨t11RRRRRRL, by decide +kernel⟩
private def x11RRRRRRR := x11RRRRRR.map (refineCell 2 10 true)
private def x11RRRRRRRL := x11RRRRRRR.map (refineCell 2 11 false)

private def t11RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h11RRRRRRRL : Pass 11 x11RRRRRRRL :=
  ⟨t11RRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRR := x11RRRRRRR.map (refineCell 2 11 true)
private def x11RRRRRRRRL := x11RRRRRRRR.map (refineCell 2 12 false)

private def t11RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h11RRRRRRRRL : Pass 11 x11RRRRRRRRL :=
  ⟨t11RRRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRRR := x11RRRRRRRR.map (refineCell 2 12 true)
private def x11RRRRRRRRRL := x11RRRRRRRRR.map (refineCell 2 13 false)

private def t11RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h11RRRRRRRRRL : Pass 11 x11RRRRRRRRRL :=
  ⟨t11RRRRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRRRR := x11RRRRRRRRR.map (refineCell 2 13 true)

private def t11RRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,5,62,72,0⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.move ⟨8,5,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 10)) (.move ⟨5,2,5,62,72,0⟩ 9)))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨27,10,5,62,72,0⟩ 9))) (.move ⟨27,10,5,62,72,0⟩ 9)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 .keep (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 10) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 8))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h11RRRRRRRRRR : Pass 11 x11RRRRRRRRRR :=
  ⟨t11RRRRRRRRRR, by decide +kernel⟩

theorem checked17_11 : Covered 17 family17 11 12 :=
  sole (branch 2 4 h11L (branch 2 5 h11RL (branch 2 6 h11RRL (branch 2 7 h11RRRL (branch 2 8 h11RRRRL (branch 2 9 h11RRRRRL (branch 2 10 h11RRRRRRL (branch 2 11 h11RRRRRRRL (branch 2 12 h11RRRRRRRRL (branch 2 13 h11RRRRRRRRRL h11RRRRRRRRRR))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_11
