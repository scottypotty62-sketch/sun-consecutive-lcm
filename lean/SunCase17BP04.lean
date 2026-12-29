import SunFamily17B

/-! # All cases at the anchor site 4 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x4L := (start family17.fields).map (refineCell 2 4 false)

private def t4L : Tree := .keep

private theorem h4L : Pass 4 x4L :=
  ⟨t4L, by decide +kernel⟩
private def x4R := (start family17.fields).map (refineCell 2 4 true)
private def x4RL := x4R.map (refineCell 2 5 false)

private def t4RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,2,5,62,72,0⟩ 7))) (.test 7 1 .keep (.move ⟨5,2,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 7)) (.move ⟨9,4,5,62,72,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨8,3,5,62,72,0⟩ 7)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 8) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 6) (.move ⟨8,5,5,62,72,0⟩ 5)) (.move ⟨2,1,5,62,72,0⟩ 5))))))))

private theorem h4RL : Pass 4 x4RL :=
  ⟨t4RL, by decide +kernel⟩
private def x4RR := x4R.map (refineCell 2 5 true)
private def x4RRL := x4RR.map (refineCell 2 6 false)

private def t4RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 7)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 6))) (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨8,3,5,62,72,0⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,5,5,62,72,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,5,5,62,72,0⟩ 6)) (.move ⟨8,3,5,62,72,0⟩ 7))))))))

private theorem h4RRL : Pass 4 x4RRL :=
  ⟨t4RRL, by decide +kernel⟩
private def x4RRR := x4RR.map (refineCell 2 6 true)
private def x4RRRL := x4RRR.map (refineCell 2 7 false)

private def t4RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨9,4,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 8) (.move ⟨2,1,5,62,72,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨8,5,5,62,72,0⟩ 5)) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,5,5,62,72,0⟩ 6))) (.move ⟨8,5,5,62,72,0⟩ 5)))))))

private theorem h4RRRL : Pass 4 x4RRRL :=
  ⟨t4RRRL, by decide +kernel⟩
private def x4RRRR := x4RRR.map (refineCell 2 7 true)
private def x4RRRRL := x4RRRR.map (refineCell 2 8 false)

private def t4RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.move ⟨16,9,5,62,72,0⟩ 5))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨16,9,5,62,72,0⟩ 5))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.move ⟨16,9,5,62,72,0⟩ 5))))))))

private theorem h4RRRRL : Pass 4 x4RRRRL :=
  ⟨t4RRRRL, by decide +kernel⟩
private def x4RRRRR := x4RRRR.map (refineCell 2 8 true)
private def x4RRRRRL := x4RRRRR.map (refineCell 2 9 false)

private def t4RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 7))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h4RRRRRL : Pass 4 x4RRRRRL :=
  ⟨t4RRRRRL, by decide +kernel⟩
private def x4RRRRRR := x4RRRRR.map (refineCell 2 9 true)
private def x4RRRRRRL := x4RRRRRR.map (refineCell 2 10 false)

private def t4RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 7))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h4RRRRRRL : Pass 4 x4RRRRRRL :=
  ⟨t4RRRRRRL, by decide +kernel⟩
private def x4RRRRRRR := x4RRRRRR.map (refineCell 2 10 true)
private def x4RRRRRRRL := x4RRRRRRR.map (refineCell 2 11 false)

private def t4RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 7))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h4RRRRRRRL : Pass 4 x4RRRRRRRL :=
  ⟨t4RRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRR := x4RRRRRRR.map (refineCell 2 11 true)
private def x4RRRRRRRRL := x4RRRRRRRR.map (refineCell 2 12 false)

private def t4RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 7))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h4RRRRRRRRL : Pass 4 x4RRRRRRRRL :=
  ⟨t4RRRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRRR := x4RRRRRRRR.map (refineCell 2 12 true)
private def x4RRRRRRRRRL := x4RRRRRRRRR.map (refineCell 2 13 false)

private def t4RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 7))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h4RRRRRRRRRL : Pass 4 x4RRRRRRRRRL :=
  ⟨t4RRRRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRRRR := x4RRRRRRRRR.map (refineCell 2 13 true)

private def t4RRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6)) (.test 7 1 .keep (.move ⟨2,1,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨2,1,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 7) (.move ⟨8,5,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 5) (.move ⟨2,1,5,62,72,0⟩ 6)) (.move ⟨5,2,5,62,72,0⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 7) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 7)) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨27,10,5,62,72,0⟩ 7))) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 1 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 6) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 6) (.move ⟨8,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨15,2,4,55,70,19660800⟩ 7))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 8) (.move ⟨90,1,3,48,62,1509949440⟩ 8)))))))))))

private theorem h4RRRRRRRRRR : Pass 4 x4RRRRRRRRRR :=
  ⟨t4RRRRRRRRRR, by decide +kernel⟩

theorem checked17_4 : Covered 17 family17 4 5 :=
  sole (branch 2 4 h4L (branch 2 5 h4RL (branch 2 6 h4RRL (branch 2 7 h4RRRL (branch 2 8 h4RRRRL (branch 2 9 h4RRRRRL (branch 2 10 h4RRRRRRL (branch 2 11 h4RRRRRRRL (branch 2 12 h4RRRRRRRRL (branch 2 13 h4RRRRRRRRRL h4RRRRRRRRRR))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_4
