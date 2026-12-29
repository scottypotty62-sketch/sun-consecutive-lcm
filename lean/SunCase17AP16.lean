import SunFamily17A

/-! # All cases at the anchor site 16 for length 17 -/
namespace SunAdjust17A
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x16L := (start family17.fields).map (refineCell 2 4 false)

private def t16L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨7,5,5,62,72,0⟩ 13)) (.test 11 1 .keep (.test 11 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11)))))) (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨7,5,5,62,72,0⟩ 13)) (.test 11 1 .keep (.test 11 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11))))))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11)))))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 11)))))))))))

private theorem h16L : Pass 16 x16L :=
  ⟨t16L, by decide +kernel⟩
private def x16R := (start family17.fields).map (refineCell 2 4 true)
private def x16RL := x16R.map (refineCell 2 5 false)

private def t16RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12)))))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12)))))))))))

private theorem h16RL : Pass 16 x16RL :=
  ⟨t16RL, by decide +kernel⟩
private def x16RR := x16R.map (refineCell 2 5 true)
private def x16RRL := x16RR.map (refineCell 2 6 false)
private def x16RRLL := x16RRL.map (refineCell 3 2 false)

private def t16RRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12))) (.move ⟨7,5,5,62,72,0⟩ 13)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,4,55,70,0⟩ 12)))))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRLL : Pass 16 x16RRLL :=
  ⟨t16RRLL, by decide +kernel⟩
private def x16RRLR := x16RRL.map (refineCell 3 2 true)
private def x16RRLRL := x16RRLR.map (refineCell 3 3 false)

private def t16RRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 14))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 14))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRLRL : Pass 16 x16RRLRL :=
  ⟨t16RRLRL, by decide +kernel⟩
private def x16RRLRR := x16RRLR.map (refineCell 3 3 true)
private def x16RRLRRL := x16RRLRR.map (refineCell 3 4 false)

private def t16RRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨4,3,5,62,72,0⟩ 14))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨8,5,5,80,85,0⟩ 13)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨4,3,5,62,72,0⟩ 14))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRLRRL : Pass 16 x16RRLRRL :=
  ⟨t16RRLRRL, by decide +kernel⟩
private def x16RRLRRR := x16RRLRR.map (refineCell 3 4 true)
private def x16RRLRRRL := x16RRLRRR.map (refineCell 3 5 false)

private def t16RRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨16,5,4,55,70,0⟩ 11))))))

private theorem h16RRLRRRL : Pass 16 x16RRLRRRL :=
  ⟨t16RRLRRRL, by decide +kernel⟩
private def x16RRLRRRR := x16RRLRRR.map (refineCell 3 5 true)

private def t16RRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨16,5,4,55,70,0⟩ 11)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 14) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 14) (.move ⟨16,5,4,55,70,0⟩ 11)))))))

private theorem h16RRLRRRR : Pass 16 x16RRLRRRR :=
  ⟨t16RRLRRRR, by decide +kernel⟩
private def x16RRR := x16RR.map (refineCell 2 6 true)
private def x16RRRL := x16RRR.map (refineCell 2 7 false)
private def x16RRRLL := x16RRRL.map (refineCell 3 2 false)

private def t16RRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 13)) (.move ⟨7,5,5,62,72,0⟩ 13)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRLL : Pass 16 x16RRRLL :=
  ⟨t16RRRLL, by decide +kernel⟩
private def x16RRRLR := x16RRRL.map (refineCell 3 2 true)
private def x16RRRLRL := x16RRRLR.map (refineCell 3 3 false)

private def t16RRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨7,5,5,62,72,0⟩ 13)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRLRL : Pass 16 x16RRRLRL :=
  ⟨t16RRRLRL, by decide +kernel⟩
private def x16RRRLRR := x16RRRLR.map (refineCell 3 3 true)
private def x16RRRLRRL := x16RRRLRR.map (refineCell 3 4 false)

private def t16RRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 13) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRLRRL : Pass 16 x16RRRLRRL :=
  ⟨t16RRRLRRL, by decide +kernel⟩
private def x16RRRLRRR := x16RRRLRR.map (refineCell 3 4 true)

private def t16RRRLRRR : Tree := (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 13) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 13) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 13) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 13) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))))))))

private theorem h16RRRLRRR : Pass 16 x16RRRLRRR :=
  ⟨t16RRRLRRR, by decide +kernel⟩
private def x16RRRR := x16RRR.map (refineCell 2 7 true)
private def x16RRRRL := x16RRRR.map (refineCell 2 8 false)
private def x16RRRRLL := x16RRRRL.map (refineCell 3 2 false)

private def t16RRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRLL : Pass 16 x16RRRRLL :=
  ⟨t16RRRRLL, by decide +kernel⟩
private def x16RRRRLR := x16RRRRL.map (refineCell 3 2 true)
private def x16RRRRLRL := x16RRRRLR.map (refineCell 3 3 false)

private def t16RRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRLRL : Pass 16 x16RRRRLRL :=
  ⟨t16RRRRLRL, by decide +kernel⟩
private def x16RRRRLRR := x16RRRRLR.map (refineCell 3 3 true)
private def x16RRRRLRRL := x16RRRRLRR.map (refineCell 3 4 false)

private def t16RRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRLRRL : Pass 16 x16RRRRLRRL :=
  ⟨t16RRRRLRRL, by decide +kernel⟩
private def x16RRRRLRRR := x16RRRRLRR.map (refineCell 3 4 true)
private def x16RRRRLRRRL := x16RRRRLRRR.map (refineCell 3 5 false)

private def t16RRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))))))

private theorem h16RRRRLRRRL : Pass 16 x16RRRRLRRRL :=
  ⟨t16RRRRLRRRL, by decide +kernel⟩
private def x16RRRRLRRRR := x16RRRRLRRR.map (refineCell 3 5 true)

private def t16RRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨16,5,4,55,70,0⟩ 11)))))))

private theorem h16RRRRLRRRR : Pass 16 x16RRRRLRRRR :=
  ⟨t16RRRRLRRRR, by decide +kernel⟩
private def x16RRRRR := x16RRRR.map (refineCell 2 8 true)
private def x16RRRRRL := x16RRRRR.map (refineCell 2 9 false)
private def x16RRRRRLL := x16RRRRRL.map (refineCell 3 2 false)

private def t16RRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRLL : Pass 16 x16RRRRRLL :=
  ⟨t16RRRRRLL, by decide +kernel⟩
private def x16RRRRRLR := x16RRRRRL.map (refineCell 3 2 true)
private def x16RRRRRLRL := x16RRRRRLR.map (refineCell 3 3 false)

private def t16RRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRLRL : Pass 16 x16RRRRRLRL :=
  ⟨t16RRRRRLRL, by decide +kernel⟩
private def x16RRRRRLRR := x16RRRRRLR.map (refineCell 3 3 true)
private def x16RRRRRLRRL := x16RRRRRLRR.map (refineCell 3 4 false)

private def t16RRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRRLRRL : Pass 16 x16RRRRRLRRL :=
  ⟨t16RRRRRLRRL, by decide +kernel⟩
private def x16RRRRRLRRR := x16RRRRRLRR.map (refineCell 3 4 true)
private def x16RRRRRLRRRL := x16RRRRRLRRR.map (refineCell 3 5 false)

private def t16RRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h16RRRRRLRRRL : Pass 16 x16RRRRRLRRRL :=
  ⟨t16RRRRRLRRRL, by decide +kernel⟩
private def x16RRRRRLRRRR := x16RRRRRLRRR.map (refineCell 3 5 true)

private def t16RRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h16RRRRRLRRRR : Pass 16 x16RRRRRLRRRR :=
  ⟨t16RRRRRLRRRR, by decide +kernel⟩
private def x16RRRRRR := x16RRRRR.map (refineCell 2 9 true)
private def x16RRRRRRL := x16RRRRRR.map (refineCell 2 10 false)
private def x16RRRRRRLL := x16RRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRLL : Pass 16 x16RRRRRRLL :=
  ⟨t16RRRRRRLL, by decide +kernel⟩
private def x16RRRRRRLR := x16RRRRRRL.map (refineCell 3 2 true)
private def x16RRRRRRLRL := x16RRRRRRLR.map (refineCell 3 3 false)

private def t16RRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRLRL : Pass 16 x16RRRRRRLRL :=
  ⟨t16RRRRRRLRL, by decide +kernel⟩
private def x16RRRRRRLRR := x16RRRRRRLR.map (refineCell 3 3 true)
private def x16RRRRRRLRRL := x16RRRRRRLRR.map (refineCell 3 4 false)

private def t16RRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRRRLRRL : Pass 16 x16RRRRRRLRRL :=
  ⟨t16RRRRRRLRRL, by decide +kernel⟩
private def x16RRRRRRLRRR := x16RRRRRRLRR.map (refineCell 3 4 true)
private def x16RRRRRRLRRRL := x16RRRRRRLRRR.map (refineCell 3 5 false)

private def t16RRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h16RRRRRRLRRRL : Pass 16 x16RRRRRRLRRRL :=
  ⟨t16RRRRRRLRRRL, by decide +kernel⟩
private def x16RRRRRRLRRRR := x16RRRRRRLRRR.map (refineCell 3 5 true)

private def t16RRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h16RRRRRRLRRRR : Pass 16 x16RRRRRRLRRRR :=
  ⟨t16RRRRRRLRRRR, by decide +kernel⟩
private def x16RRRRRRR := x16RRRRRR.map (refineCell 2 10 true)
private def x16RRRRRRRL := x16RRRRRRR.map (refineCell 2 11 false)
private def x16RRRRRRRLL := x16RRRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRLL : Pass 16 x16RRRRRRRLL :=
  ⟨t16RRRRRRRLL, by decide +kernel⟩
private def x16RRRRRRRLR := x16RRRRRRRL.map (refineCell 3 2 true)
private def x16RRRRRRRLRL := x16RRRRRRRLR.map (refineCell 3 3 false)

private def t16RRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRLRL : Pass 16 x16RRRRRRRLRL :=
  ⟨t16RRRRRRRLRL, by decide +kernel⟩
private def x16RRRRRRRLRR := x16RRRRRRRLR.map (refineCell 3 3 true)
private def x16RRRRRRRLRRL := x16RRRRRRRLRR.map (refineCell 3 4 false)

private def t16RRRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRRRRLRRL : Pass 16 x16RRRRRRRLRRL :=
  ⟨t16RRRRRRRLRRL, by decide +kernel⟩
private def x16RRRRRRRLRRR := x16RRRRRRRLRR.map (refineCell 3 4 true)
private def x16RRRRRRRLRRRL := x16RRRRRRRLRRR.map (refineCell 3 5 false)

private def t16RRRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h16RRRRRRRLRRRL : Pass 16 x16RRRRRRRLRRRL :=
  ⟨t16RRRRRRRLRRRL, by decide +kernel⟩
private def x16RRRRRRRLRRRR := x16RRRRRRRLRRR.map (refineCell 3 5 true)

private def t16RRRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h16RRRRRRRLRRRR : Pass 16 x16RRRRRRRLRRRR :=
  ⟨t16RRRRRRRLRRRR, by decide +kernel⟩
private def x16RRRRRRRR := x16RRRRRRR.map (refineCell 2 11 true)
private def x16RRRRRRRRL := x16RRRRRRRR.map (refineCell 2 12 false)
private def x16RRRRRRRRLL := x16RRRRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRRLL : Pass 16 x16RRRRRRRRLL :=
  ⟨t16RRRRRRRRLL, by decide +kernel⟩
private def x16RRRRRRRRLR := x16RRRRRRRRL.map (refineCell 3 2 true)
private def x16RRRRRRRRLRL := x16RRRRRRRRLR.map (refineCell 3 3 false)

private def t16RRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRRLRL : Pass 16 x16RRRRRRRRLRL :=
  ⟨t16RRRRRRRRLRL, by decide +kernel⟩
private def x16RRRRRRRRLRR := x16RRRRRRRRLR.map (refineCell 3 3 true)
private def x16RRRRRRRRLRRL := x16RRRRRRRRLRR.map (refineCell 3 4 false)

private def t16RRRRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRRRRRLRRL : Pass 16 x16RRRRRRRRLRRL :=
  ⟨t16RRRRRRRRLRRL, by decide +kernel⟩
private def x16RRRRRRRRLRRR := x16RRRRRRRRLRR.map (refineCell 3 4 true)
private def x16RRRRRRRRLRRRL := x16RRRRRRRRLRRR.map (refineCell 3 5 false)

private def t16RRRRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h16RRRRRRRRLRRRL : Pass 16 x16RRRRRRRRLRRRL :=
  ⟨t16RRRRRRRRLRRRL, by decide +kernel⟩
private def x16RRRRRRRRLRRRR := x16RRRRRRRRLRRR.map (refineCell 3 5 true)

private def t16RRRRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h16RRRRRRRRLRRRR : Pass 16 x16RRRRRRRRLRRRR :=
  ⟨t16RRRRRRRRLRRRR, by decide +kernel⟩
private def x16RRRRRRRRR := x16RRRRRRRR.map (refineCell 2 12 true)
private def x16RRRRRRRRRL := x16RRRRRRRRR.map (refineCell 2 13 false)
private def x16RRRRRRRRRLL := x16RRRRRRRRRL.map (refineCell 3 2 false)

private def t16RRRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRRRLL : Pass 16 x16RRRRRRRRRLL :=
  ⟨t16RRRRRRRRRLL, by decide +kernel⟩
private def x16RRRRRRRRRLR := x16RRRRRRRRRL.map (refineCell 3 2 true)
private def x16RRRRRRRRRLRL := x16RRRRRRRRRLR.map (refineCell 3 3 false)

private def t16RRRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRRRLRL : Pass 16 x16RRRRRRRRRLRL :=
  ⟨t16RRRRRRRRRLRL, by decide +kernel⟩
private def x16RRRRRRRRRLRR := x16RRRRRRRRRLR.map (refineCell 3 3 true)
private def x16RRRRRRRRRLRRL := x16RRRRRRRRRLRR.map (refineCell 3 4 false)

private def t16RRRRRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRRRRRRLRRL : Pass 16 x16RRRRRRRRRLRRL :=
  ⟨t16RRRRRRRRRLRRL, by decide +kernel⟩
private def x16RRRRRRRRRLRRR := x16RRRRRRRRRLRR.map (refineCell 3 4 true)
private def x16RRRRRRRRRLRRRL := x16RRRRRRRRRLRRR.map (refineCell 3 5 false)

private def t16RRRRRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h16RRRRRRRRRLRRRL : Pass 16 x16RRRRRRRRRLRRRL :=
  ⟨t16RRRRRRRRRLRRRL, by decide +kernel⟩
private def x16RRRRRRRRRLRRRR := x16RRRRRRRRRLRRR.map (refineCell 3 5 true)

private def t16RRRRRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h16RRRRRRRRRLRRRR : Pass 16 x16RRRRRRRRRLRRRR :=
  ⟨t16RRRRRRRRRLRRRR, by decide +kernel⟩
private def x16RRRRRRRRRR := x16RRRRRRRRR.map (refineCell 2 13 true)
private def x16RRRRRRRRRRL := x16RRRRRRRRRR.map (refineCell 3 2 false)

private def t16RRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRRRRL : Pass 16 x16RRRRRRRRRRL :=
  ⟨t16RRRRRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRRRRR := x16RRRRRRRRRR.map (refineCell 3 2 true)
private def x16RRRRRRRRRRRL := x16RRRRRRRRRRR.map (refineCell 3 3 false)

private def t16RRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 10)) (.move ⟨2,1,4,55,70,0⟩ 12))))))

private theorem h16RRRRRRRRRRRL : Pass 16 x16RRRRRRRRRRRL :=
  ⟨t16RRRRRRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRRRRRR := x16RRRRRRRRRRR.map (refineCell 3 3 true)
private def x16RRRRRRRRRRRRL := x16RRRRRRRRRRRR.map (refineCell 3 4 false)

private def t16RRRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨16,5,4,55,70,0⟩ 10)) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 15) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 11))) (.move ⟨3,2,5,80,85,0⟩ 13))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨3,1,4,55,70,0⟩ 11))))))

private theorem h16RRRRRRRRRRRRL : Pass 16 x16RRRRRRRRRRRRL :=
  ⟨t16RRRRRRRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRRRRRRR := x16RRRRRRRRRRRR.map (refineCell 3 4 true)
private def x16RRRRRRRRRRRRRL := x16RRRRRRRRRRRRR.map (refineCell 3 5 false)

private def t16RRRRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h16RRRRRRRRRRRRRL : Pass 16 x16RRRRRRRRRRRRRL :=
  ⟨t16RRRRRRRRRRRRRL, by decide +kernel⟩
private def x16RRRRRRRRRRRRRR := x16RRRRRRRRRRRRR.map (refineCell 3 5 true)

private def t16RRRRRRRRRRRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 15) (.move ⟨2,1,4,55,70,0⟩ 12)) (.move ⟨3,1,4,55,70,0⟩ 10)) (.move ⟨3,1,4,55,70,0⟩ 11))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 9) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h16RRRRRRRRRRRRRR : Pass 16 x16RRRRRRRRRRRRRR :=
  ⟨t16RRRRRRRRRRRRRR, by decide +kernel⟩

theorem checked17_16 : Covered 17 family17 16 17 :=
  sole (branch 2 4 h16L (branch 2 5 h16RL (branch 2 6 (branch 3 2 h16RRLL (branch 3 3 h16RRLRL (branch 3 4 h16RRLRRL (branch 3 5 h16RRLRRRL h16RRLRRRR)))) (branch 2 7 (branch 3 2 h16RRRLL (branch 3 3 h16RRRLRL (branch 3 4 h16RRRLRRL h16RRRLRRR))) (branch 2 8 (branch 3 2 h16RRRRLL (branch 3 3 h16RRRRLRL (branch 3 4 h16RRRRLRRL (branch 3 5 h16RRRRLRRRL h16RRRRLRRRR)))) (branch 2 9 (branch 3 2 h16RRRRRLL (branch 3 3 h16RRRRRLRL (branch 3 4 h16RRRRRLRRL (branch 3 5 h16RRRRRLRRRL h16RRRRRLRRRR)))) (branch 2 10 (branch 3 2 h16RRRRRRLL (branch 3 3 h16RRRRRRLRL (branch 3 4 h16RRRRRRLRRL (branch 3 5 h16RRRRRRLRRRL h16RRRRRRLRRRR)))) (branch 2 11 (branch 3 2 h16RRRRRRRLL (branch 3 3 h16RRRRRRRLRL (branch 3 4 h16RRRRRRRLRRL (branch 3 5 h16RRRRRRRLRRRL h16RRRRRRRLRRRR)))) (branch 2 12 (branch 3 2 h16RRRRRRRRLL (branch 3 3 h16RRRRRRRRLRL (branch 3 4 h16RRRRRRRRLRRL (branch 3 5 h16RRRRRRRRLRRRL h16RRRRRRRRLRRRR)))) (branch 2 13 (branch 3 2 h16RRRRRRRRRLL (branch 3 3 h16RRRRRRRRRLRL (branch 3 4 h16RRRRRRRRRLRRL (branch 3 5 h16RRRRRRRRRLRRRL h16RRRRRRRRRLRRRR)))) (branch 3 2 h16RRRRRRRRRRL (branch 3 3 h16RRRRRRRRRRRL (branch 3 4 h16RRRRRRRRRRRRL (branch 3 5 h16RRRRRRRRRRRRRL h16RRRRRRRRRRRRRR))))))))))))))

end SunAdjust17A
#print axioms SunAdjust17A.checked17_16
