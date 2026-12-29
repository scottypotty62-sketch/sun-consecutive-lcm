import SunFamily17B

/-! # All cases at the anchor site 16 for length 17 -/
namespace SunAdjust17B
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x16L := (start family17.fields).map (refineCell 2 4 false)

private def t16L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 9)) (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 9))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 9)) (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 9))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 11 1 .keep (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 9)) (.test 11 1 .keep (.move ⟨5,1,4,55,70,0⟩ 9))))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨5,1,4,55,70,0⟩ 10)))))))))))

private theorem h16L : Pass 16 x16L :=
  ⟨t16L, by decide +kernel⟩
private def x16R := (start family17.fields).map (refineCell 2 4 true)
private def x16RL := x16R.map (refineCell 2 5 false)

private def t16RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))))))))

private theorem h16RL : Pass 16 x16RL :=
  ⟨t16RL, by decide +kernel⟩
private def x16RR := x16R.map (refineCell 2 5 true)
private def x16RRL := x16RR.map (refineCell 2 6 false)
private def x16RRLL := x16RRL.map (refineCell 3 2 false)

private def t16RRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 13)) (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 13))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11))))))

private theorem h16RRLL : Pass 16 x16RRLL :=
  ⟨t16RRLL, by decide +kernel⟩
private def x16RRLR := x16RRL.map (refineCell 3 2 true)

private def t16RRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11)) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11))))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 11 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,5,5,62,72,0⟩ 13))) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,5,5,62,72,0⟩ 13))) (.test 5 2 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨5,2,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 11)) (.test 7 1 (.move ⟨5,1,4,55,70,0⟩ 9) (.move ⟨8,3,5,62,72,0⟩ 11)))))))))

private theorem h16RRLR : Pass 16 x16RRLR :=
  ⟨t16RRLR, by decide +kernel⟩
private def x16RRR := x16RR.map (refineCell 2 6 true)
private def x16RRRL := x16RRR.map (refineCell 2 7 false)

private def t16RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 13)) (.test 11 1 .keep (.move ⟨2,1,5,62,72,0⟩ 13))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨5,2,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11)))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 11 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 12))) (.move ⟨8,5,5,62,72,0⟩ 12)) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 11))) (.move ⟨8,5,5,62,72,0⟩ 12)) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 2 (.test 11 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨27,10,5,62,72,0⟩ 11))) (.move ⟨8,5,5,62,72,0⟩ 12)) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 11))) (.move ⟨8,5,5,62,72,0⟩ 12)))))))

private theorem h16RRRL : Pass 16 x16RRRL :=
  ⟨t16RRRL, by decide +kernel⟩
private def x16RRRR := x16RRR.map (refineCell 2 7 true)
private def x16RRRRL := x16RRRR.map (refineCell 2 8 false)

private def t16RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.move ⟨16,9,5,62,72,0⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨16,9,5,62,72,0⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨16,9,5,62,72,0⟩ 12))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.move ⟨16,9,5,62,72,0⟩ 12))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.move ⟨16,9,5,62,72,0⟩ 12))))))))

private theorem h16RRRRL : Pass 16 x16RRRRL :=
  ⟨t16RRRRL, by decide +kernel⟩
private def x16RRRRR := x16RRRR.map (refineCell 2 8 true)
private def x16RRRRRL := x16RRRRR.map (refineCell 2 9 false)
private def x16RRRRRLL := x16RRRRRL.map (refineCell 3 2 false)

private def t16RRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)))))

private theorem h16RRRRRLL : Pass 16 x16RRRRRLL :=
  ⟨t16RRRRRLL, by decide +kernel⟩
private def x16RRRRRLR := x16RRRRRL.map (refineCell 3 2 true)

private def t16RRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,2,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h16RRRRRLR : Pass 16 x16RRRRRLR :=
  ⟨t16RRRRRLR, by decide +kernel⟩
private def x16RRRRRR := x16RRRRR.map (refineCell 2 9 true)
private def x16RRRRRRL := x16RRRRRR.map (refineCell 2 10 false)
private def x16RRRRRRLL := x16RRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)))))

private theorem h16RRRRRRLL : Pass 16 x16RRRRRRLL :=
  ⟨t16RRRRRRLL, by decide +kernel⟩
private def x16RRRRRRLR := x16RRRRRRL.map (refineCell 3 2 true)

private def t16RRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,2,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h16RRRRRRLR : Pass 16 x16RRRRRRLR :=
  ⟨t16RRRRRRLR, by decide +kernel⟩
private def x16RRRRRRR := x16RRRRRR.map (refineCell 2 10 true)
private def x16RRRRRRRL := x16RRRRRRR.map (refineCell 2 11 false)
private def x16RRRRRRRLL := x16RRRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)))))

private theorem h16RRRRRRRLL : Pass 16 x16RRRRRRRLL :=
  ⟨t16RRRRRRRLL, by decide +kernel⟩
private def x16RRRRRRRLR := x16RRRRRRRL.map (refineCell 3 2 true)

private def t16RRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,2,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h16RRRRRRRLR : Pass 16 x16RRRRRRRLR :=
  ⟨t16RRRRRRRLR, by decide +kernel⟩
private def x16RRRRRRRR := x16RRRRRRR.map (refineCell 2 11 true)
private def x16RRRRRRRRL := x16RRRRRRRR.map (refineCell 2 12 false)
private def x16RRRRRRRRLL := x16RRRRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)))))

private theorem h16RRRRRRRRLL : Pass 16 x16RRRRRRRRLL :=
  ⟨t16RRRRRRRRLL, by decide +kernel⟩
private def x16RRRRRRRRLR := x16RRRRRRRRL.map (refineCell 3 2 true)

private def t16RRRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,2,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h16RRRRRRRRLR : Pass 16 x16RRRRRRRRLR :=
  ⟨t16RRRRRRRRLR, by decide +kernel⟩
private def x16RRRRRRRRR := x16RRRRRRRR.map (refineCell 2 12 true)
private def x16RRRRRRRRRL := x16RRRRRRRRR.map (refineCell 2 13 false)
private def x16RRRRRRRRRLL := x16RRRRRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)))))

private theorem h16RRRRRRRRRLL : Pass 16 x16RRRRRRRRRLL :=
  ⟨t16RRRRRRRRRLL, by decide +kernel⟩
private def x16RRRRRRRRRLR := x16RRRRRRRRRL.map (refineCell 3 2 true)

private def t16RRRRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,2,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h16RRRRRRRRRLR : Pass 16 x16RRRRRRRRRLR :=
  ⟨t16RRRRRRRRRLR, by decide +kernel⟩
private def x16RRRRRRRRRR := x16RRRRRRRRR.map (refineCell 2 13 true)
private def x16RRRRRRRRRRL := x16RRRRRRRRRR.map (refineCell 3 2 false)

private def t16RRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,3,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,3,5,62,72,0⟩ 10)))))

private theorem h16RRRRRRRRRRL : Pass 16 x16RRRRRRRRRRL :=
  ⟨t16RRRRRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRRRRR := x16RRRRRRRRRR.map (refineCell 3 2 true)

private def t16RRRRRRRRRRR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,2,5,62,72,0⟩ 11))) (.test 7 1 (.move ⟨2,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨2,1,5,62,72,0⟩ 12) (.move ⟨5,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10)) (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨27,10,5,62,72,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨27,10,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨27,10,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨8,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨8,3,5,62,72,0⟩ 11) (.move ⟨8,1,4,55,70,31457280⟩ 9))) (.test 5 3 (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨5,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨8,1,4,55,70,31457280⟩ 9) (.move ⟨90,1,3,48,62,1509949440⟩ 8))))))))))

private theorem h16RRRRRRRRRRR : Pass 16 x16RRRRRRRRRRR :=
  ⟨t16RRRRRRRRRRR, by decide +kernel⟩

theorem checked17_16 : Covered 17 family17 16 17 :=
  sole (branch 2 4 h16L (branch 2 5 h16RL (branch 2 6 (branch 3 2 h16RRLL h16RRLR) (branch 2 7 h16RRRL (branch 2 8 h16RRRRL (branch 2 9 (branch 3 2 h16RRRRRLL h16RRRRRLR) (branch 2 10 (branch 3 2 h16RRRRRRLL h16RRRRRRLR) (branch 2 11 (branch 3 2 h16RRRRRRRLL h16RRRRRRRLR) (branch 2 12 (branch 3 2 h16RRRRRRRRLL h16RRRRRRRRLR) (branch 2 13 (branch 3 2 h16RRRRRRRRRLL h16RRRRRRRRRLR) (branch 3 2 h16RRRRRRRRRRL h16RRRRRRRRRRR)))))))))))

end SunAdjust17B
#print axioms SunAdjust17B.checked17_16
