import SunFamily17A

/-! # All cases at the anchor site 12 for length 17 -/
namespace SunAdjust17A
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x12L := (start family17.fields).map (refineCell 2 4 false)

private def t12L : Tree := .keep

private theorem h12L : Pass 12 x12L :=
  ⟨t12L, by decide +kernel⟩
private def x12R := (start family17.fields).map (refineCell 2 4 true)
private def x12RL := x12R.map (refineCell 2 5 false)

private def t12RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨11,9,5,62,72,0⟩ 11)) (.test 7 2 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 10)) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 10)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨4,3,5,62,72,0⟩ 11)) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨4,3,5,62,72,0⟩ 11))))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 8)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 11) (.move ⟨3,2,5,80,85,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 8)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 11) (.move ⟨4,3,5,62,72,0⟩ 11))) (.test 5 3 (.test 7 1 (.test 11 1 (.move ⟨3,2,5,80,85,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨4,3,5,62,72,0⟩ 11)) (.test 7 1 (.test 11 1 (.move ⟨3,2,5,80,85,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨4,3,5,62,72,0⟩ 11))))) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 9)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 11) (.move ⟨3,1,4,55,70,0⟩ 10))) (.move ⟨6,5,5,62,72,0⟩ 11)) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 9)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 11) (.move ⟨3,1,4,55,70,0⟩ 10))) (.move ⟨6,5,5,62,72,0⟩ 11)) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 9)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 11) (.move ⟨3,1,4,55,70,0⟩ 10))) (.move ⟨6,5,5,62,72,0⟩ 11)))))))

private theorem h12RL : Pass 12 x12RL :=
  ⟨t12RL, by decide +kernel⟩
private def x12RR := x12R.map (refineCell 2 5 true)
private def x12RRL := x12RR.map (refineCell 2 6 false)

private def t12RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨6,5,5,62,72,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 10)) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.move ⟨4,3,5,62,72,0⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 11) (.move ⟨8,5,5,80,85,0⟩ 10)) (.move ⟨4,3,5,62,72,0⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨8,5,5,80,85,0⟩ 10)) (.move ⟨4,3,5,62,72,0⟩ 11))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨8,5,5,80,85,0⟩ 10)) (.move ⟨4,3,5,62,72,0⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨8,5,5,80,85,0⟩ 10)) (.move ⟨4,3,5,62,72,0⟩ 11))))))))

private theorem h12RRL : Pass 12 x12RRL :=
  ⟨t12RRL, by decide +kernel⟩
private def x12RRR := x12RR.map (refineCell 2 6 true)
private def x12RRRL := x12RRR.map (refineCell 2 7 false)

private def t12RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10)) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨8,5,5,80,85,0⟩ 10))))))))))

private theorem h12RRRL : Pass 12 x12RRRL :=
  ⟨t12RRRL, by decide +kernel⟩
private def x12RRRR := x12RRR.map (refineCell 2 7 true)
private def x12RRRRL := x12RRRR.map (refineCell 2 8 false)
private def x12RRRRLL := x12RRRRL.map (refineCell 3 2 false)

private def t12RRRRLL : Tree := .keep

private theorem h12RRRRLL : Pass 12 x12RRRRLL :=
  ⟨t12RRRRLL, by decide +kernel⟩
private def x12RRRRLR := x12RRRRL.map (refineCell 3 2 true)
private def x12RRRRLRL := x12RRRRLR.map (refineCell 3 3 false)

private def t12RRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRLRL : Pass 12 x12RRRRLRL :=
  ⟨t12RRRRLRL, by decide +kernel⟩
private def x12RRRRLRR := x12RRRRLR.map (refineCell 3 3 true)

private def t12RRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 9)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 9)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 9)))))))))

private theorem h12RRRRLRR : Pass 12 x12RRRRLRR :=
  ⟨t12RRRRLRR, by decide +kernel⟩
private def x12RRRRR := x12RRRR.map (refineCell 2 8 true)
private def x12RRRRRL := x12RRRRR.map (refineCell 2 9 false)
private def x12RRRRRLL := x12RRRRRL.map (refineCell 3 2 false)

private def t12RRRRRLL : Tree := .keep

private theorem h12RRRRRLL : Pass 12 x12RRRRRLL :=
  ⟨t12RRRRRLL, by decide +kernel⟩
private def x12RRRRRLR := x12RRRRRL.map (refineCell 3 2 true)
private def x12RRRRRLRL := x12RRRRRLR.map (refineCell 3 3 false)

private def t12RRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRRLRL : Pass 12 x12RRRRRLRL :=
  ⟨t12RRRRRLRL, by decide +kernel⟩
private def x12RRRRRLRR := x12RRRRRLR.map (refineCell 3 3 true)

private def t12RRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h12RRRRRLRR : Pass 12 x12RRRRRLRR :=
  ⟨t12RRRRRLRR, by decide +kernel⟩
private def x12RRRRRR := x12RRRRR.map (refineCell 2 9 true)
private def x12RRRRRRL := x12RRRRRR.map (refineCell 2 10 false)
private def x12RRRRRRLL := x12RRRRRRL.map (refineCell 3 2 false)

private def t12RRRRRRLL : Tree := .keep

private theorem h12RRRRRRLL : Pass 12 x12RRRRRRLL :=
  ⟨t12RRRRRRLL, by decide +kernel⟩
private def x12RRRRRRLR := x12RRRRRRL.map (refineCell 3 2 true)
private def x12RRRRRRLRL := x12RRRRRRLR.map (refineCell 3 3 false)

private def t12RRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRRRLRL : Pass 12 x12RRRRRRLRL :=
  ⟨t12RRRRRRLRL, by decide +kernel⟩
private def x12RRRRRRLRR := x12RRRRRRLR.map (refineCell 3 3 true)

private def t12RRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h12RRRRRRLRR : Pass 12 x12RRRRRRLRR :=
  ⟨t12RRRRRRLRR, by decide +kernel⟩
private def x12RRRRRRR := x12RRRRRR.map (refineCell 2 10 true)
private def x12RRRRRRRL := x12RRRRRRR.map (refineCell 2 11 false)
private def x12RRRRRRRLL := x12RRRRRRRL.map (refineCell 3 2 false)

private def t12RRRRRRRLL : Tree := .keep

private theorem h12RRRRRRRLL : Pass 12 x12RRRRRRRLL :=
  ⟨t12RRRRRRRLL, by decide +kernel⟩
private def x12RRRRRRRLR := x12RRRRRRRL.map (refineCell 3 2 true)
private def x12RRRRRRRLRL := x12RRRRRRRLR.map (refineCell 3 3 false)

private def t12RRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRRRRLRL : Pass 12 x12RRRRRRRLRL :=
  ⟨t12RRRRRRRLRL, by decide +kernel⟩
private def x12RRRRRRRLRR := x12RRRRRRRLR.map (refineCell 3 3 true)

private def t12RRRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h12RRRRRRRLRR : Pass 12 x12RRRRRRRLRR :=
  ⟨t12RRRRRRRLRR, by decide +kernel⟩
private def x12RRRRRRRR := x12RRRRRRR.map (refineCell 2 11 true)
private def x12RRRRRRRRL := x12RRRRRRRR.map (refineCell 2 12 false)
private def x12RRRRRRRRLL := x12RRRRRRRRL.map (refineCell 3 2 false)

private def t12RRRRRRRRLL : Tree := .keep

private theorem h12RRRRRRRRLL : Pass 12 x12RRRRRRRRLL :=
  ⟨t12RRRRRRRRLL, by decide +kernel⟩
private def x12RRRRRRRRLR := x12RRRRRRRRL.map (refineCell 3 2 true)
private def x12RRRRRRRRLRL := x12RRRRRRRRLR.map (refineCell 3 3 false)

private def t12RRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRRRRRLRL : Pass 12 x12RRRRRRRRLRL :=
  ⟨t12RRRRRRRRLRL, by decide +kernel⟩
private def x12RRRRRRRRLRR := x12RRRRRRRRLR.map (refineCell 3 3 true)

private def t12RRRRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h12RRRRRRRRLRR : Pass 12 x12RRRRRRRRLRR :=
  ⟨t12RRRRRRRRLRR, by decide +kernel⟩
private def x12RRRRRRRRR := x12RRRRRRRR.map (refineCell 2 12 true)
private def x12RRRRRRRRRL := x12RRRRRRRRR.map (refineCell 2 13 false)
private def x12RRRRRRRRRLL := x12RRRRRRRRRL.map (refineCell 3 2 false)

private def t12RRRRRRRRRLL : Tree := .keep

private theorem h12RRRRRRRRRLL : Pass 12 x12RRRRRRRRRLL :=
  ⟨t12RRRRRRRRRLL, by decide +kernel⟩
private def x12RRRRRRRRRLR := x12RRRRRRRRRL.map (refineCell 3 2 true)
private def x12RRRRRRRRRLRL := x12RRRRRRRRRLR.map (refineCell 3 3 false)

private def t12RRRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRRRRRRLRL : Pass 12 x12RRRRRRRRRLRL :=
  ⟨t12RRRRRRRRRLRL, by decide +kernel⟩
private def x12RRRRRRRRRLRR := x12RRRRRRRRRLR.map (refineCell 3 3 true)

private def t12RRRRRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h12RRRRRRRRRLRR : Pass 12 x12RRRRRRRRRLRR :=
  ⟨t12RRRRRRRRRLRR, by decide +kernel⟩
private def x12RRRRRRRRRR := x12RRRRRRRRR.map (refineCell 2 13 true)
private def x12RRRRRRRRRRL := x12RRRRRRRRRR.map (refineCell 3 2 false)

private def t12RRRRRRRRRRL : Tree := .keep

private theorem h12RRRRRRRRRRL : Pass 12 x12RRRRRRRRRRL :=
  ⟨t12RRRRRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRRRRR := x12RRRRRRRRRR.map (refineCell 3 2 true)
private def x12RRRRRRRRRRRL := x12RRRRRRRRRRR.map (refineCell 3 3 false)

private def t12RRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨1,1,5,62,72,0⟩ 12))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 12) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 12) (.move ⟨2,1,4,55,70,0⟩ 10))))))

private theorem h12RRRRRRRRRRRL : Pass 12 x12RRRRRRRRRRRL :=
  ⟨t12RRRRRRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRRRRRR := x12RRRRRRRRRRR.map (refineCell 3 3 true)

private def t12RRRRRRRRRRRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 9)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 11) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 11) (.move ⟨2,1,4,55,70,0⟩ 10))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 9) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h12RRRRRRRRRRRR : Pass 12 x12RRRRRRRRRRRR :=
  ⟨t12RRRRRRRRRRRR, by decide +kernel⟩

theorem checked17_12 : Covered 17 family17 12 13 :=
  sole (branch 2 4 h12L (branch 2 5 h12RL (branch 2 6 h12RRL (branch 2 7 h12RRRL (branch 2 8 (branch 3 2 h12RRRRLL (branch 3 3 h12RRRRLRL h12RRRRLRR)) (branch 2 9 (branch 3 2 h12RRRRRLL (branch 3 3 h12RRRRRLRL h12RRRRRLRR)) (branch 2 10 (branch 3 2 h12RRRRRRLL (branch 3 3 h12RRRRRRLRL h12RRRRRRLRR)) (branch 2 11 (branch 3 2 h12RRRRRRRLL (branch 3 3 h12RRRRRRRLRL h12RRRRRRRLRR)) (branch 2 12 (branch 3 2 h12RRRRRRRRLL (branch 3 3 h12RRRRRRRRLRL h12RRRRRRRRLRR)) (branch 2 13 (branch 3 2 h12RRRRRRRRRLL (branch 3 3 h12RRRRRRRRRLRL h12RRRRRRRRRLRR)) (branch 3 2 h12RRRRRRRRRRL (branch 3 3 h12RRRRRRRRRRRL h12RRRRRRRRRRRR))))))))))))

end SunAdjust17A
#print axioms SunAdjust17A.checked17_12
