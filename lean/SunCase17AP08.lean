import SunFamily17A

/-! # All cases at the anchor site 8 for length 17 -/
namespace SunAdjust17A
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x8L := (start family17.fields).map (refineCell 2 4 false)

private def t8L : Tree := .keep

private theorem h8L : Pass 8 x8L :=
  ⟨t8L, by decide +kernel⟩
private def x8R := (start family17.fields).map (refineCell 2 4 true)
private def x8RL := x8R.map (refineCell 2 5 false)

private def t8RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,80,85,0⟩ 8)) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 8)) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 8)) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 8)) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,3,5,62,72,0⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 8)) (.move ⟨4,3,5,62,72,0⟩ 8))))))))

private theorem h8RL : Pass 8 x8RL :=
  ⟨t8RL, by decide +kernel⟩
private def x8RR := x8R.map (refineCell 2 5 true)
private def x8RRL := x8RR.map (refineCell 2 6 false)

private def t8RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8))))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 8))) (.move ⟨8,5,5,80,85,0⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))) (.move ⟨8,5,5,80,85,0⟩ 8)) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,80,85,0⟩ 8))) (.move ⟨8,5,5,80,85,0⟩ 8)) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,80,85,0⟩ 8))) (.move ⟨8,5,5,80,85,0⟩ 8)) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨8,5,5,80,85,0⟩ 8))) (.move ⟨8,5,5,80,85,0⟩ 8)))))))

private theorem h8RRL : Pass 8 x8RRL :=
  ⟨t8RRL, by decide +kernel⟩
private def x8RRR := x8RR.map (refineCell 2 6 true)
private def x8RRRL := x8RRR.map (refineCell 2 7 false)
private def x8RRRLL := x8RRRL.map (refineCell 3 2 false)

private def t8RRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRLL : Pass 8 x8RRRLL :=
  ⟨t8RRRLL, by decide +kernel⟩
private def x8RRRLR := x8RRRL.map (refineCell 3 2 true)

private def t8RRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))))))))))

private theorem h8RRRLR : Pass 8 x8RRRLR :=
  ⟨t8RRRLR, by decide +kernel⟩
private def x8RRRR := x8RRR.map (refineCell 2 7 true)
private def x8RRRRL := x8RRRR.map (refineCell 2 8 false)
private def x8RRRRLL := x8RRRRL.map (refineCell 3 2 false)

private def t8RRRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRLL : Pass 8 x8RRRRLL :=
  ⟨t8RRRRLL, by decide +kernel⟩
private def x8RRRRLR := x8RRRRL.map (refineCell 3 2 true)

private def t8RRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨16,5,4,55,70,0⟩ 8))))))))))

private theorem h8RRRRLR : Pass 8 x8RRRRLR :=
  ⟨t8RRRRLR, by decide +kernel⟩
private def x8RRRRR := x8RRRR.map (refineCell 2 8 true)
private def x8RRRRRL := x8RRRRR.map (refineCell 2 9 false)
private def x8RRRRRLL := x8RRRRRL.map (refineCell 3 2 false)

private def t8RRRRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRRLL : Pass 8 x8RRRRRLL :=
  ⟨t8RRRRRLL, by decide +kernel⟩
private def x8RRRRRLR := x8RRRRRL.map (refineCell 3 2 true)

private def t8RRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))))))

private theorem h8RRRRRLR : Pass 8 x8RRRRRLR :=
  ⟨t8RRRRRLR, by decide +kernel⟩
private def x8RRRRRR := x8RRRRR.map (refineCell 2 9 true)
private def x8RRRRRRL := x8RRRRRR.map (refineCell 2 10 false)
private def x8RRRRRRLL := x8RRRRRRL.map (refineCell 3 2 false)

private def t8RRRRRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRRRLL : Pass 8 x8RRRRRRLL :=
  ⟨t8RRRRRRLL, by decide +kernel⟩
private def x8RRRRRRLR := x8RRRRRRL.map (refineCell 3 2 true)

private def t8RRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))))))

private theorem h8RRRRRRLR : Pass 8 x8RRRRRRLR :=
  ⟨t8RRRRRRLR, by decide +kernel⟩
private def x8RRRRRRR := x8RRRRRR.map (refineCell 2 10 true)
private def x8RRRRRRRL := x8RRRRRRR.map (refineCell 2 11 false)
private def x8RRRRRRRLL := x8RRRRRRRL.map (refineCell 3 2 false)

private def t8RRRRRRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRRRRLL : Pass 8 x8RRRRRRRLL :=
  ⟨t8RRRRRRRLL, by decide +kernel⟩
private def x8RRRRRRRLR := x8RRRRRRRL.map (refineCell 3 2 true)

private def t8RRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))))))

private theorem h8RRRRRRRLR : Pass 8 x8RRRRRRRLR :=
  ⟨t8RRRRRRRLR, by decide +kernel⟩
private def x8RRRRRRRR := x8RRRRRRR.map (refineCell 2 11 true)
private def x8RRRRRRRRL := x8RRRRRRRR.map (refineCell 2 12 false)
private def x8RRRRRRRRLL := x8RRRRRRRRL.map (refineCell 3 2 false)

private def t8RRRRRRRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRRRRRLL : Pass 8 x8RRRRRRRRLL :=
  ⟨t8RRRRRRRRLL, by decide +kernel⟩
private def x8RRRRRRRRLR := x8RRRRRRRRL.map (refineCell 3 2 true)

private def t8RRRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))))))

private theorem h8RRRRRRRRLR : Pass 8 x8RRRRRRRRLR :=
  ⟨t8RRRRRRRRLR, by decide +kernel⟩
private def x8RRRRRRRRR := x8RRRRRRRR.map (refineCell 2 12 true)
private def x8RRRRRRRRRL := x8RRRRRRRRR.map (refineCell 2 13 false)
private def x8RRRRRRRRRLL := x8RRRRRRRRRL.map (refineCell 3 2 false)

private def t8RRRRRRRRRLL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRRRRRRLL : Pass 8 x8RRRRRRRRRLL :=
  ⟨t8RRRRRRRRRLL, by decide +kernel⟩
private def x8RRRRRRRRRLR := x8RRRRRRRRRL.map (refineCell 3 2 true)

private def t8RRRRRRRRRLR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))))))

private theorem h8RRRRRRRRRLR : Pass 8 x8RRRRRRRRRLR :=
  ⟨t8RRRRRRRRRLR, by decide +kernel⟩
private def x8RRRRRRRRRR := x8RRRRRRRRR.map (refineCell 2 13 true)
private def x8RRRRRRRRRRL := x8RRRRRRRRRR.map (refineCell 3 2 false)

private def t8RRRRRRRRRRL : Tree := (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.move ⟨7,5,5,62,72,0⟩ 8)) (.test 5 3 (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)) (.test 7 1 .keep (.move ⟨4,3,5,62,72,0⟩ 7)))))

private theorem h8RRRRRRRRRRL : Pass 8 x8RRRRRRRRRRL :=
  ⟨t8RRRRRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRRRRR := x8RRRRRRRRRR.map (refineCell 3 2 true)

private def t8RRRRRRRRRRR : Tree := (.test 3 3 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7)) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨6,5,5,62,72,0⟩ 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 3 6 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,5,62,72,0⟩ 8) (.test 7 2 (.move ⟨1,1,5,62,72,0⟩ 8) (.move ⟨4,1,4,55,70,31457280⟩ 8))) (.test 5 3 (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨2,1,4,55,70,0⟩ 8) (.test 7 2 (.move ⟨2,1,4,55,70,0⟩ 8) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))))))

private theorem h8RRRRRRRRRRR : Pass 8 x8RRRRRRRRRRR :=
  ⟨t8RRRRRRRRRRR, by decide +kernel⟩

theorem checked17_8 : Covered 17 family17 8 9 :=
  sole (branch 2 4 h8L (branch 2 5 h8RL (branch 2 6 h8RRL (branch 2 7 (branch 3 2 h8RRRLL h8RRRLR) (branch 2 8 (branch 3 2 h8RRRRLL h8RRRRLR) (branch 2 9 (branch 3 2 h8RRRRRLL h8RRRRRLR) (branch 2 10 (branch 3 2 h8RRRRRRLL h8RRRRRRLR) (branch 2 11 (branch 3 2 h8RRRRRRRLL h8RRRRRRRLR) (branch 2 12 (branch 3 2 h8RRRRRRRRLL h8RRRRRRRRLR) (branch 2 13 (branch 3 2 h8RRRRRRRRRLL h8RRRRRRRRRLR) (branch 3 2 h8RRRRRRRRRRL h8RRRRRRRRRRR)))))))))))

end SunAdjust17A
#print axioms SunAdjust17A.checked17_8
