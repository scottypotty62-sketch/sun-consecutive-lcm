import SunFamily17A

/-! # All cases at the anchor site 0 for length 17 -/
namespace SunAdjust17A
open SunAdjust SunAdjust17
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x0L := (start family17.fields).map (refineCell 2 4 false)

private def t0L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨7,5,5,62,72,0⟩ 3)) (.test 11 1 .keep (.test 11 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5)))))) (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨7,5,5,62,72,0⟩ 3)) (.test 11 1 .keep (.test 11 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5))))))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5)))))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,4,55,70,0⟩ 5)))))))))))

private theorem h0L : Pass 0 x0L :=
  ⟨t0L, by decide +kernel⟩
private def x0R := (start family17.fields).map (refineCell 2 4 true)
private def x0RL := x0R.map (refineCell 2 5 false)

private def t0RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4)))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4)))))) (.test 3 6 (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4)))))) (.test 5 1 .keep (.test 5 2 .keep (.test 5 3 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 .keep (.test 7 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4)))))))))))

private theorem h0RL : Pass 0 x0RL :=
  ⟨t0RL, by decide +kernel⟩
private def x0RR := x0R.map (refineCell 2 5 true)
private def x0RRL := x0RR.map (refineCell 2 6 false)
private def x0RRLL := x0RRL.map (refineCell 3 2 false)

private def t0RRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4))) (.move ⟨7,5,5,62,72,0⟩ 3)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,4,55,70,0⟩ 4)))))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRLL : Pass 0 x0RRLL :=
  ⟨t0RRLL, by decide +kernel⟩
private def x0RRLR := x0RRL.map (refineCell 3 2 true)
private def x0RRLRL := x0RRLR.map (refineCell 3 3 false)

private def t0RRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 2))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 2))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRLRL : Pass 0 x0RRLRL :=
  ⟨t0RRLRL, by decide +kernel⟩
private def x0RRLRR := x0RRLR.map (refineCell 3 3 true)
private def x0RRLRRL := x0RRLRR.map (refineCell 3 4 false)

private def t0RRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨4,3,5,62,72,0⟩ 2))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨8,5,5,80,85,0⟩ 3)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨4,3,5,62,72,0⟩ 2))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRLRRL : Pass 0 x0RRLRRL :=
  ⟨t0RRLRRL, by decide +kernel⟩
private def x0RRLRRR := x0RRLRR.map (refineCell 3 4 true)
private def x0RRLRRRL := x0RRLRRR.map (refineCell 3 5 false)

private def t0RRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨16,5,4,55,70,0⟩ 6))))))

private theorem h0RRLRRRL : Pass 0 x0RRLRRRL :=
  ⟨t0RRLRRRL, by decide +kernel⟩
private def x0RRLRRRR := x0RRLRRR.map (refineCell 3 5 true)

private def t0RRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨16,5,4,55,70,0⟩ 6)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,3,5,62,72,0⟩ 2) (.test 7 2 (.move ⟨4,3,5,62,72,0⟩ 2) (.move ⟨16,5,4,55,70,0⟩ 6)))))))

private theorem h0RRLRRRR : Pass 0 x0RRLRRRR :=
  ⟨t0RRLRRRR, by decide +kernel⟩
private def x0RRR := x0RR.map (refineCell 2 6 true)
private def x0RRRL := x0RRR.map (refineCell 2 7 false)
private def x0RRRLL := x0RRRL.map (refineCell 3 2 false)

private def t0RRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨4,3,5,62,72,0⟩ 3)) (.move ⟨7,5,5,62,72,0⟩ 3)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRLL : Pass 0 x0RRRLL :=
  ⟨t0RRRLL, by decide +kernel⟩
private def x0RRRLR := x0RRRL.map (refineCell 3 2 true)
private def x0RRRLRL := x0RRRLR.map (refineCell 3 3 false)

private def t0RRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 7 3 (.test 11 1 .keep (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨7,5,5,62,72,0⟩ 3)))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRLRL : Pass 0 x0RRRLRL :=
  ⟨t0RRRLRL, by decide +kernel⟩
private def x0RRRLRR := x0RRRLR.map (refineCell 3 3 true)
private def x0RRRLRRL := x0RRRLRR.map (refineCell 3 4 false)

private def t0RRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 3) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRLRRL : Pass 0 x0RRRLRRL :=
  ⟨t0RRRLRRL, by decide +kernel⟩
private def x0RRRLRRR := x0RRRLRR.map (refineCell 3 4 true)

private def t0RRRLRRR : Tree := (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 3) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6)))))) (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 3) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.move ⟨8,5,5,80,85,0⟩ 3) (.test 7 2 (.move ⟨8,5,5,80,85,0⟩ 3) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))))))))

private theorem h0RRRLRRR : Pass 0 x0RRRLRRR :=
  ⟨t0RRRLRRR, by decide +kernel⟩
private def x0RRRR := x0RRR.map (refineCell 2 7 true)
private def x0RRRRL := x0RRRR.map (refineCell 2 8 false)
private def x0RRRRLL := x0RRRRL.map (refineCell 3 2 false)

private def t0RRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRLL : Pass 0 x0RRRRLL :=
  ⟨t0RRRRLL, by decide +kernel⟩
private def x0RRRRLR := x0RRRRL.map (refineCell 3 2 true)
private def x0RRRRLRL := x0RRRRLR.map (refineCell 3 3 false)

private def t0RRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRLRL : Pass 0 x0RRRRLRL :=
  ⟨t0RRRRLRL, by decide +kernel⟩
private def x0RRRRLRR := x0RRRRLR.map (refineCell 3 3 true)
private def x0RRRRLRRL := x0RRRRLRR.map (refineCell 3 4 false)

private def t0RRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.test 11 2 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRLRRL : Pass 0 x0RRRRLRRL :=
  ⟨t0RRRRLRRL, by decide +kernel⟩
private def x0RRRRLRRR := x0RRRRLRR.map (refineCell 3 4 true)
private def x0RRRRLRRRL := x0RRRRLRRR.map (refineCell 3 5 false)

private def t0RRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))))))

private theorem h0RRRRLRRRL : Pass 0 x0RRRRLRRRL :=
  ⟨t0RRRRLRRRL, by decide +kernel⟩
private def x0RRRRLRRRR := x0RRRRLRRR.map (refineCell 3 5 true)

private def t0RRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨16,5,4,55,70,0⟩ 6)))))))

private theorem h0RRRRLRRRR : Pass 0 x0RRRRLRRRR :=
  ⟨t0RRRRLRRRR, by decide +kernel⟩
private def x0RRRRR := x0RRRR.map (refineCell 2 8 true)
private def x0RRRRRL := x0RRRRR.map (refineCell 2 9 false)
private def x0RRRRRLL := x0RRRRRL.map (refineCell 3 2 false)

private def t0RRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRLL : Pass 0 x0RRRRRLL :=
  ⟨t0RRRRRLL, by decide +kernel⟩
private def x0RRRRRLR := x0RRRRRL.map (refineCell 3 2 true)
private def x0RRRRRLRL := x0RRRRRLR.map (refineCell 3 3 false)

private def t0RRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRLRL : Pass 0 x0RRRRRLRL :=
  ⟨t0RRRRRLRL, by decide +kernel⟩
private def x0RRRRRLRR := x0RRRRRLR.map (refineCell 3 3 true)
private def x0RRRRRLRRL := x0RRRRRLRR.map (refineCell 3 4 false)

private def t0RRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRRLRRL : Pass 0 x0RRRRRLRRL :=
  ⟨t0RRRRRLRRL, by decide +kernel⟩
private def x0RRRRRLRRR := x0RRRRRLRR.map (refineCell 3 4 true)
private def x0RRRRRLRRRL := x0RRRRRLRRR.map (refineCell 3 5 false)

private def t0RRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h0RRRRRLRRRL : Pass 0 x0RRRRRLRRRL :=
  ⟨t0RRRRRLRRRL, by decide +kernel⟩
private def x0RRRRRLRRRR := x0RRRRRLRRR.map (refineCell 3 5 true)

private def t0RRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h0RRRRRLRRRR : Pass 0 x0RRRRRLRRRR :=
  ⟨t0RRRRRLRRRR, by decide +kernel⟩
private def x0RRRRRR := x0RRRRR.map (refineCell 2 9 true)
private def x0RRRRRRL := x0RRRRRR.map (refineCell 2 10 false)
private def x0RRRRRRLL := x0RRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRLL : Pass 0 x0RRRRRRLL :=
  ⟨t0RRRRRRLL, by decide +kernel⟩
private def x0RRRRRRLR := x0RRRRRRL.map (refineCell 3 2 true)
private def x0RRRRRRLRL := x0RRRRRRLR.map (refineCell 3 3 false)

private def t0RRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRLRL : Pass 0 x0RRRRRRLRL :=
  ⟨t0RRRRRRLRL, by decide +kernel⟩
private def x0RRRRRRLRR := x0RRRRRRLR.map (refineCell 3 3 true)
private def x0RRRRRRLRRL := x0RRRRRRLRR.map (refineCell 3 4 false)

private def t0RRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRRRLRRL : Pass 0 x0RRRRRRLRRL :=
  ⟨t0RRRRRRLRRL, by decide +kernel⟩
private def x0RRRRRRLRRR := x0RRRRRRLRR.map (refineCell 3 4 true)
private def x0RRRRRRLRRRL := x0RRRRRRLRRR.map (refineCell 3 5 false)

private def t0RRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h0RRRRRRLRRRL : Pass 0 x0RRRRRRLRRRL :=
  ⟨t0RRRRRRLRRRL, by decide +kernel⟩
private def x0RRRRRRLRRRR := x0RRRRRRLRRR.map (refineCell 3 5 true)

private def t0RRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h0RRRRRRLRRRR : Pass 0 x0RRRRRRLRRRR :=
  ⟨t0RRRRRRLRRRR, by decide +kernel⟩
private def x0RRRRRRR := x0RRRRRR.map (refineCell 2 10 true)
private def x0RRRRRRRL := x0RRRRRRR.map (refineCell 2 11 false)
private def x0RRRRRRRLL := x0RRRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRLL : Pass 0 x0RRRRRRRLL :=
  ⟨t0RRRRRRRLL, by decide +kernel⟩
private def x0RRRRRRRLR := x0RRRRRRRL.map (refineCell 3 2 true)
private def x0RRRRRRRLRL := x0RRRRRRRLR.map (refineCell 3 3 false)

private def t0RRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRLRL : Pass 0 x0RRRRRRRLRL :=
  ⟨t0RRRRRRRLRL, by decide +kernel⟩
private def x0RRRRRRRLRR := x0RRRRRRRLR.map (refineCell 3 3 true)
private def x0RRRRRRRLRRL := x0RRRRRRRLRR.map (refineCell 3 4 false)

private def t0RRRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRRRRLRRL : Pass 0 x0RRRRRRRLRRL :=
  ⟨t0RRRRRRRLRRL, by decide +kernel⟩
private def x0RRRRRRRLRRR := x0RRRRRRRLRR.map (refineCell 3 4 true)
private def x0RRRRRRRLRRRL := x0RRRRRRRLRRR.map (refineCell 3 5 false)

private def t0RRRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h0RRRRRRRLRRRL : Pass 0 x0RRRRRRRLRRRL :=
  ⟨t0RRRRRRRLRRRL, by decide +kernel⟩
private def x0RRRRRRRLRRRR := x0RRRRRRRLRRR.map (refineCell 3 5 true)

private def t0RRRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h0RRRRRRRLRRRR : Pass 0 x0RRRRRRRLRRRR :=
  ⟨t0RRRRRRRLRRRR, by decide +kernel⟩
private def x0RRRRRRRR := x0RRRRRRR.map (refineCell 2 11 true)
private def x0RRRRRRRRL := x0RRRRRRRR.map (refineCell 2 12 false)
private def x0RRRRRRRRLL := x0RRRRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRRLL : Pass 0 x0RRRRRRRRLL :=
  ⟨t0RRRRRRRRLL, by decide +kernel⟩
private def x0RRRRRRRRLR := x0RRRRRRRRL.map (refineCell 3 2 true)
private def x0RRRRRRRRLRL := x0RRRRRRRRLR.map (refineCell 3 3 false)

private def t0RRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRRLRL : Pass 0 x0RRRRRRRRLRL :=
  ⟨t0RRRRRRRRLRL, by decide +kernel⟩
private def x0RRRRRRRRLRR := x0RRRRRRRRLR.map (refineCell 3 3 true)
private def x0RRRRRRRRLRRL := x0RRRRRRRRLRR.map (refineCell 3 4 false)

private def t0RRRRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRRRRRLRRL : Pass 0 x0RRRRRRRRLRRL :=
  ⟨t0RRRRRRRRLRRL, by decide +kernel⟩
private def x0RRRRRRRRLRRR := x0RRRRRRRRLRR.map (refineCell 3 4 true)
private def x0RRRRRRRRLRRRL := x0RRRRRRRRLRRR.map (refineCell 3 5 false)

private def t0RRRRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h0RRRRRRRRLRRRL : Pass 0 x0RRRRRRRRLRRRL :=
  ⟨t0RRRRRRRRLRRRL, by decide +kernel⟩
private def x0RRRRRRRRLRRRR := x0RRRRRRRRLRRR.map (refineCell 3 5 true)

private def t0RRRRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h0RRRRRRRRLRRRR : Pass 0 x0RRRRRRRRLRRRR :=
  ⟨t0RRRRRRRRLRRRR, by decide +kernel⟩
private def x0RRRRRRRRR := x0RRRRRRRR.map (refineCell 2 12 true)
private def x0RRRRRRRRRL := x0RRRRRRRRR.map (refineCell 2 13 false)
private def x0RRRRRRRRRLL := x0RRRRRRRRRL.map (refineCell 3 2 false)

private def t0RRRRRRRRRLL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRRRLL : Pass 0 x0RRRRRRRRRLL :=
  ⟨t0RRRRRRRRRLL, by decide +kernel⟩
private def x0RRRRRRRRRLR := x0RRRRRRRRRL.map (refineCell 3 2 true)
private def x0RRRRRRRRRLRL := x0RRRRRRRRRLR.map (refineCell 3 3 false)

private def t0RRRRRRRRRLRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRRRLRL : Pass 0 x0RRRRRRRRRLRL :=
  ⟨t0RRRRRRRRRLRL, by decide +kernel⟩
private def x0RRRRRRRRRLRR := x0RRRRRRRRRLR.map (refineCell 3 3 true)
private def x0RRRRRRRRRLRRL := x0RRRRRRRRRLRR.map (refineCell 3 4 false)

private def t0RRRRRRRRRLRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRRRRRRLRRL : Pass 0 x0RRRRRRRRRLRRL :=
  ⟨t0RRRRRRRRRLRRL, by decide +kernel⟩
private def x0RRRRRRRRRLRRR := x0RRRRRRRRRLRR.map (refineCell 3 4 true)
private def x0RRRRRRRRRLRRRL := x0RRRRRRRRRLRRR.map (refineCell 3 5 false)

private def t0RRRRRRRRRLRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h0RRRRRRRRRLRRRL : Pass 0 x0RRRRRRRRRLRRRL :=
  ⟨t0RRRRRRRRRLRRRL, by decide +kernel⟩
private def x0RRRRRRRRRLRRRR := x0RRRRRRRRRLRRR.map (refineCell 3 5 true)

private def t0RRRRRRRRRLRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h0RRRRRRRRRLRRRR : Pass 0 x0RRRRRRRRRLRRRR :=
  ⟨t0RRRRRRRRRLRRRR, by decide +kernel⟩
private def x0RRRRRRRRRR := x0RRRRRRRRR.map (refineCell 2 13 true)
private def x0RRRRRRRRRRL := x0RRRRRRRRRR.map (refineCell 3 2 false)

private def t0RRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨4,3,5,62,72,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRRRRL : Pass 0 x0RRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRRRR := x0RRRRRRRRRR.map (refineCell 3 2 true)
private def x0RRRRRRRRRRRL := x0RRRRRRRRRRR.map (refineCell 3 3 false)

private def t0RRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨8,5,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))) (.test 7 1 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 .keep (.move ⟨2,1,4,55,70,0⟩ 6)) (.move ⟨2,1,4,55,70,0⟩ 4))))))

private theorem h0RRRRRRRRRRRL : Pass 0 x0RRRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRRRRR := x0RRRRRRRRRRR.map (refineCell 3 3 true)
private def x0RRRRRRRRRRRRL := x0RRRRRRRRRRRR.map (refineCell 3 4 false)

private def t0RRRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨16,5,4,55,70,0⟩ 6)) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 2 (.test 7 1 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.test 7 2 (.test 11 1 (.move ⟨6,5,5,62,72,0⟩ 1) (.test 11 2 (.move ⟨6,5,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 5))) (.move ⟨3,2,5,80,85,0⟩ 3))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨3,1,4,55,70,0⟩ 5))))))

private theorem h0RRRRRRRRRRRRL : Pass 0 x0RRRRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRRRRRR := x0RRRRRRRRRRRR.map (refineCell 3 4 true)
private def x0RRRRRRRRRRRRRL := x0RRRRRRRRRRRRR.map (refineCell 3 5 false)

private def t0RRRRRRRRRRRRRL : Tree := (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))))))

private theorem h0RRRRRRRRRRRRRL : Pass 0 x0RRRRRRRRRRRRRL :=
  ⟨t0RRRRRRRRRRRRRL, by decide +kernel⟩
private def x0RRRRRRRRRRRRRR := x0RRRRRRRRRRRRR.map (refineCell 3 5 true)

private def t0RRRRRRRRRRRRRR : Tree := (.test 3 6 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))) (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 2 (.test 7 1 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.test 7 2 (.test 11 1 (.test 13 1 (.move ⟨1,1,5,62,72,0⟩ 1) (.move ⟨2,1,4,55,70,0⟩ 4)) (.move ⟨3,1,4,55,70,0⟩ 6)) (.move ⟨3,1,4,55,70,0⟩ 5))) (.test 5 3 (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8))) (.test 7 1 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.test 7 2 (.move ⟨4,1,4,55,70,31457280⟩ 7) (.move ⟨48,1,3,80,85,1530920960⟩ 8)))))))

private theorem h0RRRRRRRRRRRRRR : Pass 0 x0RRRRRRRRRRRRRR :=
  ⟨t0RRRRRRRRRRRRRR, by decide +kernel⟩

theorem checked17_0 : Covered 17 family17 0 1 :=
  sole (branch 2 4 h0L (branch 2 5 h0RL (branch 2 6 (branch 3 2 h0RRLL (branch 3 3 h0RRLRL (branch 3 4 h0RRLRRL (branch 3 5 h0RRLRRRL h0RRLRRRR)))) (branch 2 7 (branch 3 2 h0RRRLL (branch 3 3 h0RRRLRL (branch 3 4 h0RRRLRRL h0RRRLRRR))) (branch 2 8 (branch 3 2 h0RRRRLL (branch 3 3 h0RRRRLRL (branch 3 4 h0RRRRLRRL (branch 3 5 h0RRRRLRRRL h0RRRRLRRRR)))) (branch 2 9 (branch 3 2 h0RRRRRLL (branch 3 3 h0RRRRRLRL (branch 3 4 h0RRRRRLRRL (branch 3 5 h0RRRRRLRRRL h0RRRRRLRRRR)))) (branch 2 10 (branch 3 2 h0RRRRRRLL (branch 3 3 h0RRRRRRLRL (branch 3 4 h0RRRRRRLRRL (branch 3 5 h0RRRRRRLRRRL h0RRRRRRLRRRR)))) (branch 2 11 (branch 3 2 h0RRRRRRRLL (branch 3 3 h0RRRRRRRLRL (branch 3 4 h0RRRRRRRLRRL (branch 3 5 h0RRRRRRRLRRRL h0RRRRRRRLRRRR)))) (branch 2 12 (branch 3 2 h0RRRRRRRRLL (branch 3 3 h0RRRRRRRRLRL (branch 3 4 h0RRRRRRRRLRRL (branch 3 5 h0RRRRRRRRLRRRL h0RRRRRRRRLRRRR)))) (branch 2 13 (branch 3 2 h0RRRRRRRRRLL (branch 3 3 h0RRRRRRRRRLRL (branch 3 4 h0RRRRRRRRRLRRL (branch 3 5 h0RRRRRRRRRLRRRL h0RRRRRRRRRLRRRR)))) (branch 3 2 h0RRRRRRRRRRL (branch 3 3 h0RRRRRRRRRRRL (branch 3 4 h0RRRRRRRRRRRRL (branch 3 5 h0RRRRRRRRRRRRRL h0RRRRRRRRRRRRRR))))))))))))))

end SunAdjust17A
#print axioms SunAdjust17A.checked17_0
