import SunFamily17A

/-! # All cases at the anchor site 4 for length 17 -/
namespace SunAdjust17A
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

private def t4RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨11,9,5,62,72,0⟩ 5)) (.test 7 2 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 6)) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 6)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨4,3,5,62,72,0⟩ 5)) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨4,3,5,62,72,0⟩ 5))))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 8)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 5) (.move ⟨3,2,5,80,85,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 8)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 5) (.move ⟨4,3,5,62,72,0⟩ 5))) (.test 5 3 (.test 7 1 (.test 11 1 (.move ⟨3,2,5,80,85,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨4,3,5,62,72,0⟩ 5)) (.test 7 1 (.test 11 1 (.move ⟨3,2,5,80,85,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨4,3,5,62,72,0⟩ 5))))) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 7)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 5) (.move ⟨3,1,4,55,70,0⟩ 6))) (.move ⟨6,5,5,62,72,0⟩ 5)) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 7)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 5) (.move ⟨3,1,4,55,70,0⟩ 6))) (.move ⟨6,5,5,62,72,0⟩ 5)) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 7)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 5) (.move ⟨3,1,4,55,70,0⟩ 6))) (.move ⟨6,5,5,62,72,0⟩ 5)))))))

private theorem h4RL : Pass 4 x4RL :=
  ⟨t4RL, by decide +kernel⟩
private def x4RR := x4R.map (refineCell 2 5 true)
private def x4RRL := x4RR.map (refineCell 2 6 false)

private def t4RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨6,5,5,62,72,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 6)) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.move ⟨4,3,5,62,72,0⟩ 5))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.move ⟨7,5,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 5) (.move ⟨8,5,5,80,85,0⟩ 6)) (.move ⟨4,3,5,62,72,0⟩ 5))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨8,5,5,80,85,0⟩ 6)) (.move ⟨4,3,5,62,72,0⟩ 5))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨8,5,5,80,85,0⟩ 6)) (.move ⟨4,3,5,62,72,0⟩ 5))) (.test 5 1 (.test 7 1 (.move ⟨6,5,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨6,5,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨8,5,5,80,85,0⟩ 6)) (.move ⟨4,3,5,62,72,0⟩ 5))))))))

private theorem h4RRL : Pass 4 x4RRL :=
  ⟨t4RRL, by decide +kernel⟩
private def x4RRR := x4RR.map (refineCell 2 6 true)
private def x4RRRL := x4RRR.map (refineCell 2 7 false)

private def t4RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6)))))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6)) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨8,5,5,80,85,0⟩ 6))))))))))

private theorem h4RRRL : Pass 4 x4RRRL :=
  ⟨t4RRRL, by decide +kernel⟩
private def x4RRRR := x4RRR.map (refineCell 2 7 true)
private def x4RRRRL := x4RRRR.map (refineCell 2 8 false)
private def x4RRRRLL := x4RRRRL.map (refineCell 3 2 false)

private def t4RRRRLL : Tree := .keep

private theorem h4RRRRLL : Pass 4 x4RRRRLL :=
  ⟨t4RRRRLL, by decide +kernel⟩
private def x4RRRRLR := x4RRRRL.map (refineCell 3 2 true)
private def x4RRRRLRL := x4RRRRLR.map (refineCell 3 3 false)

private def t4RRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRLRL : Pass 4 x4RRRRLRL :=
  ⟨t4RRRRLRL, by decide +kernel⟩
private def x4RRRRLRR := x4RRRRLR.map (refineCell 3 3 true)

private def t4RRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 7)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 7)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 7)))))))))

private theorem h4RRRRLRR : Pass 4 x4RRRRLRR :=
  ⟨t4RRRRLRR, by decide +kernel⟩
private def x4RRRRR := x4RRRR.map (refineCell 2 8 true)
private def x4RRRRRL := x4RRRRR.map (refineCell 2 9 false)
private def x4RRRRRLL := x4RRRRRL.map (refineCell 3 2 false)

private def t4RRRRRLL : Tree := .keep

private theorem h4RRRRRLL : Pass 4 x4RRRRRLL :=
  ⟨t4RRRRRLL, by decide +kernel⟩
private def x4RRRRRLR := x4RRRRRL.map (refineCell 3 2 true)
private def x4RRRRRLRL := x4RRRRRLR.map (refineCell 3 3 false)

private def t4RRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRRLRL : Pass 4 x4RRRRRLRL :=
  ⟨t4RRRRRLRL, by decide +kernel⟩
private def x4RRRRRLRR := x4RRRRRLR.map (refineCell 3 3 true)

private def t4RRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h4RRRRRLRR : Pass 4 x4RRRRRLRR :=
  ⟨t4RRRRRLRR, by decide +kernel⟩
private def x4RRRRRR := x4RRRRR.map (refineCell 2 9 true)
private def x4RRRRRRL := x4RRRRRR.map (refineCell 2 10 false)
private def x4RRRRRRLL := x4RRRRRRL.map (refineCell 3 2 false)

private def t4RRRRRRLL : Tree := .keep

private theorem h4RRRRRRLL : Pass 4 x4RRRRRRLL :=
  ⟨t4RRRRRRLL, by decide +kernel⟩
private def x4RRRRRRLR := x4RRRRRRL.map (refineCell 3 2 true)
private def x4RRRRRRLRL := x4RRRRRRLR.map (refineCell 3 3 false)

private def t4RRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRRRLRL : Pass 4 x4RRRRRRLRL :=
  ⟨t4RRRRRRLRL, by decide +kernel⟩
private def x4RRRRRRLRR := x4RRRRRRLR.map (refineCell 3 3 true)

private def t4RRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h4RRRRRRLRR : Pass 4 x4RRRRRRLRR :=
  ⟨t4RRRRRRLRR, by decide +kernel⟩
private def x4RRRRRRR := x4RRRRRR.map (refineCell 2 10 true)
private def x4RRRRRRRL := x4RRRRRRR.map (refineCell 2 11 false)
private def x4RRRRRRRLL := x4RRRRRRRL.map (refineCell 3 2 false)

private def t4RRRRRRRLL : Tree := .keep

private theorem h4RRRRRRRLL : Pass 4 x4RRRRRRRLL :=
  ⟨t4RRRRRRRLL, by decide +kernel⟩
private def x4RRRRRRRLR := x4RRRRRRRL.map (refineCell 3 2 true)
private def x4RRRRRRRLRL := x4RRRRRRRLR.map (refineCell 3 3 false)

private def t4RRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRRRRLRL : Pass 4 x4RRRRRRRLRL :=
  ⟨t4RRRRRRRLRL, by decide +kernel⟩
private def x4RRRRRRRLRR := x4RRRRRRRLR.map (refineCell 3 3 true)

private def t4RRRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h4RRRRRRRLRR : Pass 4 x4RRRRRRRLRR :=
  ⟨t4RRRRRRRLRR, by decide +kernel⟩
private def x4RRRRRRRR := x4RRRRRRR.map (refineCell 2 11 true)
private def x4RRRRRRRRL := x4RRRRRRRR.map (refineCell 2 12 false)
private def x4RRRRRRRRLL := x4RRRRRRRRL.map (refineCell 3 2 false)

private def t4RRRRRRRRLL : Tree := .keep

private theorem h4RRRRRRRRLL : Pass 4 x4RRRRRRRRLL :=
  ⟨t4RRRRRRRRLL, by decide +kernel⟩
private def x4RRRRRRRRLR := x4RRRRRRRRL.map (refineCell 3 2 true)
private def x4RRRRRRRRLRL := x4RRRRRRRRLR.map (refineCell 3 3 false)

private def t4RRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRRRRRLRL : Pass 4 x4RRRRRRRRLRL :=
  ⟨t4RRRRRRRRLRL, by decide +kernel⟩
private def x4RRRRRRRRLRR := x4RRRRRRRRLR.map (refineCell 3 3 true)

private def t4RRRRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h4RRRRRRRRLRR : Pass 4 x4RRRRRRRRLRR :=
  ⟨t4RRRRRRRRLRR, by decide +kernel⟩
private def x4RRRRRRRRR := x4RRRRRRRR.map (refineCell 2 12 true)
private def x4RRRRRRRRRL := x4RRRRRRRRR.map (refineCell 2 13 false)
private def x4RRRRRRRRRLL := x4RRRRRRRRRL.map (refineCell 3 2 false)

private def t4RRRRRRRRRLL : Tree := .keep

private theorem h4RRRRRRRRRLL : Pass 4 x4RRRRRRRRRLL :=
  ⟨t4RRRRRRRRRLL, by decide +kernel⟩
private def x4RRRRRRRRRLR := x4RRRRRRRRRL.map (refineCell 3 2 true)
private def x4RRRRRRRRRLRL := x4RRRRRRRRRLR.map (refineCell 3 3 false)

private def t4RRRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRRRRRRLRL : Pass 4 x4RRRRRRRRRLRL :=
  ⟨t4RRRRRRRRRLRL, by decide +kernel⟩
private def x4RRRRRRRRRLRR := x4RRRRRRRRRLR.map (refineCell 3 3 true)

private def t4RRRRRRRRRLRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h4RRRRRRRRRLRR : Pass 4 x4RRRRRRRRRLRR :=
  ⟨t4RRRRRRRRRLRR, by decide +kernel⟩
private def x4RRRRRRRRRR := x4RRRRRRRRR.map (refineCell 2 13 true)
private def x4RRRRRRRRRRL := x4RRRRRRRRRR.map (refineCell 3 2 false)

private def t4RRRRRRRRRRL : Tree := .keep

private theorem h4RRRRRRRRRRL : Pass 4 x4RRRRRRRRRRL :=
  ⟨t4RRRRRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRRRRR := x4RRRRRRRRRR.map (refineCell 3 2 true)
private def x4RRRRRRRRRRRL := x4RRRRRRRRRRR.map (refineCell 3 3 false)

private def t4RRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨1,1,5,62,72,0⟩ 4))) (.test 5 3 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 4) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 4) (.move ⟨2,1,4,55,70,0⟩ 6))))))

private theorem h4RRRRRRRRRRRL : Pass 4 x4RRRRRRRRRRRL :=
  ⟨t4RRRRRRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRRRRRR := x4RRRRRRRRRRR.map (refineCell 3 3 true)

private def t4RRRRRRRRRRRR : Tree := (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 7)))))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 5) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 5) (.move ⟨2,1,4,55,70,0⟩ 6))) (.test 5 3 (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨3,1,4,55,70,0⟩ 7) (.test 7 2 (.move ⟨3,1,4,55,70,0⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))))

private theorem h4RRRRRRRRRRRR : Pass 4 x4RRRRRRRRRRRR :=
  ⟨t4RRRRRRRRRRRR, by decide +kernel⟩

theorem checked17_4 : Covered 17 family17 4 5 :=
  sole (branch 2 4 h4L (branch 2 5 h4RL (branch 2 6 h4RRL (branch 2 7 h4RRRL (branch 2 8 (branch 3 2 h4RRRRLL (branch 3 3 h4RRRRLRL h4RRRRLRR)) (branch 2 9 (branch 3 2 h4RRRRRLL (branch 3 3 h4RRRRRLRL h4RRRRRLRR)) (branch 2 10 (branch 3 2 h4RRRRRRLL (branch 3 3 h4RRRRRRLRL h4RRRRRRLRR)) (branch 2 11 (branch 3 2 h4RRRRRRRLL (branch 3 3 h4RRRRRRRLRL h4RRRRRRRLRR)) (branch 2 12 (branch 3 2 h4RRRRRRRRLL (branch 3 3 h4RRRRRRRRLRL h4RRRRRRRRLRR)) (branch 2 13 (branch 3 2 h4RRRRRRRRRLL (branch 3 3 h4RRRRRRRRRLRL h4RRRRRRRRRLRR)) (branch 3 2 h4RRRRRRRRRRL (branch 3 3 h4RRRRRRRRRRRL h4RRRRRRRRRRRR))))))))))))

end SunAdjust17A
#print axioms SunAdjust17A.checked17_4
