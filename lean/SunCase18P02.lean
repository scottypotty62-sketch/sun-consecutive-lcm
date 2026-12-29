import SunFamily18

/-! # All cases at the anchor site 2 for length 18 -/
namespace SunAdjust18
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x2L := (start family18.fields).map (refineCell 2 4 false)

private def t2L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move ⟨7,3,5,56,70,0⟩ 5))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,1,5,56,70,0⟩ 5)))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,1,5,56,70,0⟩ 5))))))))

private theorem h2L : Pass 2 x2L :=
  ⟨t2L, by decide +kernel⟩
private def x2R := (start family18.fields).map (refineCell 2 4 true)
private def x2RL := x2R.map (refineCell 2 5 false)

private def t2RL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 .keep (.move ⟨11,4,5,56,70,0⟩ 6)))) (.test 5 2 (.test 7 1 .keep (.move ⟨5,3,6,80,79,0⟩ 4)) (.test 7 1 (.move ⟨5,3,6,80,79,0⟩ 4) (.move ⟨7,3,5,56,70,0⟩ 6)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move ⟨3,1,5,56,70,0⟩ 6)) (.move ⟨11,4,5,56,70,0⟩ 6)) (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5))))))

private theorem h2RL : Pass 2 x2RL :=
  ⟨t2RL, by decide +kernel⟩
private def x2RR := x2R.map (refineCell 2 5 true)
private def x2RRL := x2RR.map (refineCell 2 6 false)

private def t2RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨4,3,6,76,77,0⟩ 3)) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,80,79,0⟩ 5) (.move ⟨4,3,6,76,77,0⟩ 3)) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6)))))))

private theorem h2RRL : Pass 2 x2RRL :=
  ⟨t2RRL, by decide +kernel⟩
private def x2RRR := x2RR.map (refineCell 2 6 true)
private def x2RRRL := x2RRR.map (refineCell 2 7 false)

private def t2RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,80,79,0⟩ 5) (.test 7 2 (.move ⟨2,1,6,80,79,0⟩ 5) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨8,3,5,56,70,0⟩ 6)))))))

private theorem h2RRRL : Pass 2 x2RRRL :=
  ⟨t2RRRL, by decide +kernel⟩
private def x2RRRR := x2RRR.map (refineCell 2 7 true)
private def x2RRRRL := x2RRRR.map (refineCell 2 8 false)

private def t2RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h2RRRRL : Pass 2 x2RRRRL :=
  ⟨t2RRRRL, by decide +kernel⟩
private def x2RRRRR := x2RRRR.map (refineCell 2 8 true)
private def x2RRRRRL := x2RRRRR.map (refineCell 2 9 false)

private def t2RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h2RRRRRL : Pass 2 x2RRRRRL :=
  ⟨t2RRRRRL, by decide +kernel⟩
private def x2RRRRRR := x2RRRRR.map (refineCell 2 9 true)
private def x2RRRRRRL := x2RRRRRR.map (refineCell 2 10 false)

private def t2RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨72,1,3,42,58,7516192768⟩ 8)))))))))

private theorem h2RRRRRRL : Pass 2 x2RRRRRRL :=
  ⟨t2RRRRRRL, by decide +kernel⟩
private def x2RRRRRRR := x2RRRRRR.map (refineCell 2 10 true)
private def x2RRRRRRRL := x2RRRRRRR.map (refineCell 2 11 false)

private def t2RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h2RRRRRRRL : Pass 2 x2RRRRRRRL :=
  ⟨t2RRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRR := x2RRRRRRR.map (refineCell 2 11 true)
private def x2RRRRRRRRL := x2RRRRRRRR.map (refineCell 2 12 false)

private def t2RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h2RRRRRRRRL : Pass 2 x2RRRRRRRRL :=
  ⟨t2RRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRR := x2RRRRRRRR.map (refineCell 2 12 true)
private def x2RRRRRRRRRL := x2RRRRRRRRR.map (refineCell 2 13 false)

private def t2RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))

private theorem h2RRRRRRRRRL : Pass 2 x2RRRRRRRRRL :=
  ⟨t2RRRRRRRRRL, by decide +kernel⟩
private def x2RRRRRRRRRR := x2RRRRRRRRR.map (refineCell 2 13 true)

private def t2RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8))))))))) (.test 3 2 (.test 5 1 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 5 2 (.test 7 1 .keep (.move ⟨2,1,6,80,79,0⟩ 5)) (.move ⟨2,1,6,80,79,0⟩ 5))) (.test 3 3 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.move ⟨2,1,6,80,79,0⟩ 5)) (.test 3 4 (.test 5 1 (.move ⟨8,3,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨5,2,5,56,70,0⟩ 6) (.move ⟨3,1,5,56,70,0⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.move ⟨9,4,5,56,70,0⟩ 6))) (.test 5 1 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 5 2 (.move ⟨3,1,5,56,70,0⟩ 6) (.test 7 1 (.move ⟨4,1,4,52,67,0⟩ 7) (.test 7 2 (.move ⟨4,1,4,52,67,0⟩ 7) (.move ⟨64,1,3,42,58,4294967296⟩ 8)))))))))))

private theorem h2RRRRRRRRRR : Pass 2 x2RRRRRRRRRR :=
  ⟨t2RRRRRRRRRR, by decide +kernel⟩

theorem checked18_2 : Covered 18 family18 2 3 :=
  sole (branch 2 4 h2L (branch 2 5 h2RL (branch 2 6 h2RRL (branch 2 7 h2RRRL (branch 2 8 h2RRRRL (branch 2 9 h2RRRRRL (branch 2 10 h2RRRRRRL (branch 2 11 h2RRRRRRRL (branch 2 12 h2RRRRRRRRL (branch 2 13 h2RRRRRRRRRL h2RRRRRRRRRR))))))))))

end SunAdjust18
#print axioms SunAdjust18.checked18_2
