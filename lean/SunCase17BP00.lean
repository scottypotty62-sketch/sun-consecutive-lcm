import SunFamily17B

/-! # All cases at the anchor site 0 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x0L := (start family17.fields).map (refineCell 2 4 false)

private def t0L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 7)) (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 7))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 7)) (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 7))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 7)) (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 7))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 6)))))))))))

private theorem h0L : Pass 0 x0L :=
  ⟨t0L, by decide +kernel⟩
private def x0R := (start family17.fields).map (refineCell 2 4 true)
private def x0RL := x0R.map (refineCell 2 5 false)

private def t0RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))))))))

private theorem h0RL : Pass 0 x0RL :=
  ⟨t0RL, by decide +kernel⟩
private def x0RR := x0R.map (refineCell 2 5 true)
private def x0RRL := x0RR.map (refineCell 2 6 false)
private def x0RRLL := x0RRL.map (refineCell 3 2 false)

private def t0RRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 3)) (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 3))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5))))))

private theorem h0RRLL : Pass 0 x0RRLL :=
  ⟨t0RRLL, by decide +kernel⟩
private def x0RRLR := x0RRL.map (refineCell 3 2 true)

private def t0RRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5)) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5))))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 11 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,5,5,62,72,0⟩ 3))) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,5,5,62,72,0⟩ 3))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 5)) (.test 7 1 (.move ⟨5,1,4,55,70,0⟩ 7) (.move ⟨8,3,5,62,72,0⟩ 5)))))))))

private theorem h0RRLR : Pass 0 x0RRLR :=
  ⟨t0RRLR, by decide +kernel⟩
private def x0RRR := x0RR.map (refineCell 2 6 true)
private def x0RRRL := x0RRR.map (refineCell 2 7 false)

private def t0RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 3)) (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 3))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5)))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 11 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 4))) (.move ⟨8,5,5,62,72,0⟩ 4)) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 5))) (.move ⟨8,5,5,62,72,0⟩ 4)) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨27,10,5,62,72,0⟩ 5))) (.move ⟨8,5,5,62,72,0⟩ 4)) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 5))) (.move ⟨8,5,5,62,72,0⟩ 4)))))))

private theorem h0RRRL : Pass 0 x0RRRL :=
  ⟨t0RRRL, by decide +kernel⟩
private def x0RRRR := x0RRR.map (refineCell 2 7 true)
private def x0RRRRL := x0RRRR.map (refineCell 2 8 false)

private def t0RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.move ⟨16,9,5,62,72,0⟩ 4))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨16,9,5,62,72,0⟩ 4))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨16,9,5,62,72,0⟩ 4))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.move ⟨16,9,5,62,72,0⟩ 4))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.move ⟨16,9,5,62,72,0⟩ 4))))))))

private theorem h0RRRRL : Pass 0 x0RRRRL :=
  ⟨t0RRRRL, by decide +kernel⟩
private def x0RRRRR := x0RRRR.map (refineCell 2 8 true)
private def x0RRRRRL := x0RRRRR.map (refineCell 2 9 false)
private def x0RRRRRLL := x0RRRRRL.map (refineCell 3 2 false)

private def t0RRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)))))

private theorem h0RRRRRLL : Pass 0 x0RRRRRLL :=
  ⟨t0RRRRRLL, by decide +kernel⟩
private def x0RRRRRLR := x0RRRRRL.map (refineCell 3 2 true)

private def t0RRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,2,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h0RRRRRLR : Pass 0 x0RRRRRLR :=
  ⟨t0RRRRRLR, by decide +kernel⟩
private def x0RRRRRR := x0RRRRR.map (refineCell 2 9 true)
private def x0RRRRRRL := x0RRRRRR.map (refineCell 2 10 false)
private def x0RRRRRRLL := x0RRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)))))

private theorem h0RRRRRRLL : Pass 0 x0RRRRRRLL :=
  ⟨t0RRRRRRLL, by decide +kernel⟩
private def x0RRRRRRLR := x0RRRRRRL.map (refineCell 3 2 true)

private def t0RRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,2,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h0RRRRRRLR : Pass 0 x0RRRRRRLR :=
  ⟨t0RRRRRRLR, by decide +kernel⟩
private def x0RRRRRRR := x0RRRRRR.map (refineCell 2 10 true)
private def x0RRRRRRRL := x0RRRRRRR.map (refineCell 2 11 false)
private def x0RRRRRRRLL := x0RRRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)))))

private theorem h0RRRRRRRLL : Pass 0 x0RRRRRRRLL :=
  ⟨t0RRRRRRRLL, by decide +kernel⟩
private def x0RRRRRRRLR := x0RRRRRRRL.map (refineCell 3 2 true)

private def t0RRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,2,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h0RRRRRRRLR : Pass 0 x0RRRRRRRLR :=
  ⟨t0RRRRRRRLR, by decide +kernel⟩
private def x0RRRRRRRR := x0RRRRRRR.map (refineCell 2 11 true)
private def x0RRRRRRRRL := x0RRRRRRRR.map (refineCell 2 12 false)
private def x0RRRRRRRRLL := x0RRRRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)))))

private theorem h0RRRRRRRRLL : Pass 0 x0RRRRRRRRLL :=
  ⟨t0RRRRRRRRLL, by decide +kernel⟩
private def x0RRRRRRRRLR := x0RRRRRRRRL.map (refineCell 3 2 true)

private def t0RRRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,2,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h0RRRRRRRRLR : Pass 0 x0RRRRRRRRLR :=
  ⟨t0RRRRRRRRLR, by decide +kernel⟩
private def x0RRRRRRRRR := x0RRRRRRRR.map (refineCell 2 12 true)
private def x0RRRRRRRRRL := x0RRRRRRRRR.map (refineCell 2 13 false)
private def x0RRRRRRRRRLL := x0RRRRRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)))))

private theorem h0RRRRRRRRRLL : Pass 0 x0RRRRRRRRRLL :=
  ⟨t0RRRRRRRRRLL, by decide +kernel⟩
private def x0RRRRRRRRRLR := x0RRRRRRRRRL.map (refineCell 3 2 true)

private def t0RRRRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,2,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h0RRRRRRRRRLR : Pass 0 x0RRRRRRRRRLR :=
  ⟨t0RRRRRRRRRLR, by decide +kernel⟩
private def x0RRRRRRRRRR := x0RRRRRRRRR.map (refineCell 2 13 true)
private def x0RRRRRRRRRRL := x0RRRRRRRRRR.map (refineCell 3 2 false)

private def t0RRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,3,5,62,72,0⟩ 6)))))

private theorem h0RRRRRRRRRRL : Pass 0 x0RRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRRRR := x0RRRRRRRRRR.map (refineCell 3 2 true)

private def t0RRRRRRRRRRR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,2,5,62,72,0⟩ 5))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 4) (.move ⟨5,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨27,10,5,62,72,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 5) (.move ⟨8,1,4,55,70,31457280⟩ 7))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨5,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 7) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h0RRRRRRRRRRR : Pass 0 x0RRRRRRRRRRR :=
  ⟨t0RRRRRRRRRRR, by decide +kernel⟩

theorem checked17_0 : Covered 17 family17 0 1 :=
  sole (branch 2 4 h0L (branch 2 5 h0RL (branch 2 6 (branch 3 2 h0RRLL h0RRLR) (branch 2 7 h0RRRL (branch 2 8 h0RRRRL (branch 2 9 (branch 3 2 h0RRRRRLL h0RRRRRLR) (branch 2 10 (branch 3 2 h0RRRRRRLL h0RRRRRRLR) (branch 2 11 (branch 3 2 h0RRRRRRRLL h0RRRRRRRLR) (branch 2 12 (branch 3 2 h0RRRRRRRRLL h0RRRRRRRRLR) (branch 2 13 (branch 3 2 h0RRRRRRRRRLL h0RRRRRRRRRLR) (branch 3 2 h0RRRRRRRRRRL h0RRRRRRRRRRR)))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_0
