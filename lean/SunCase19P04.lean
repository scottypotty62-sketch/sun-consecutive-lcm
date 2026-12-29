import SunFamily19

/-! # All cases at the anchor site 4 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x4L := (start family19.fields).map (refineCell 2 4 false)

private def t4L : Tree := .keep

private theorem h4L : Pass 4 x4L :=
  ⟨t4L, by decide +kernel⟩
private def x4R := (start family19.fields).map (refineCell 2 4 true)
private def x4RL := x4R.map (refineCell 2 5 false)

private def t4RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 7)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,2,6,60,76⟩ 6)))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 (.test 13 1 .keep (.move ⟨2,1,6,60,76⟩ 7)) (.test 11 2 (.test 13 1 .keep (.move ⟨2,1,6,60,76⟩ 7)) (.move ⟨2,1,6,60,76⟩ 7))) (.test 7 2 (.move ⟨7,3,6,60,76⟩ 7) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨5,2,6,60,76⟩ 7) (.test 7 2 (.move ⟨5,2,6,60,76⟩ 7) (.move ⟨2,1,6,60,76⟩ 7))) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 6) (.test 7 2 (.move ⟨3,2,6,60,76⟩ 6) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 6) (.test 7 2 (.move ⟨3,2,6,60,76⟩ 6) (.move ⟨2,1,6,60,76⟩ 7))) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 6) (.test 7 2 (.move ⟨3,2,6,60,76⟩ 6) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 6) (.test 7 2 (.move ⟨3,2,6,60,76⟩ 6) (.move ⟨2,1,6,60,76⟩ 7))) (.move ⟨2,1,6,60,76⟩ 7)))))))

private theorem h4RL : Pass 4 x4RL :=
  ⟨t4RL, by decide +kernel⟩
private def x4RR := x4R.map (refineCell 2 5 true)
private def x4RRL := x4RR.map (refineCell 2 6 false)

private def t4RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 6)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨5,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.move ⟨4,3,6,60,76⟩ 5))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.move ⟨4,3,6,60,76⟩ 5)))))))

private theorem h4RRL : Pass 4 x4RRL :=
  ⟨t4RRL, by decide +kernel⟩
private def x4RRR := x4RR.map (refineCell 2 6 true)
private def x4RRRL := x4RRR.map (refineCell 2 7 false)

private def t4RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 6)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨3,1,5,60,74⟩ 7))) (.move ⟨8,3,6,60,76⟩ 7)))))))

private theorem h4RRRL : Pass 4 x4RRRL :=
  ⟨t4RRRL, by decide +kernel⟩
private def x4RRRR := x4RRR.map (refineCell 2 7 true)
private def x4RRRRL := x4RRRR.map (refineCell 2 8 false)

private def t4RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h4RRRRL : Pass 4 x4RRRRL :=
  ⟨t4RRRRL, by decide +kernel⟩
private def x4RRRRR := x4RRRR.map (refineCell 2 8 true)
private def x4RRRRRL := x4RRRRR.map (refineCell 2 9 false)

private def t4RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h4RRRRRL : Pass 4 x4RRRRRL :=
  ⟨t4RRRRRL, by decide +kernel⟩
private def x4RRRRRR := x4RRRRR.map (refineCell 2 9 true)
private def x4RRRRRRL := x4RRRRRR.map (refineCell 2 10 false)

private def t4RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h4RRRRRRL : Pass 4 x4RRRRRRL :=
  ⟨t4RRRRRRL, by decide +kernel⟩
private def x4RRRRRRR := x4RRRRRR.map (refineCell 2 10 true)
private def x4RRRRRRRL := x4RRRRRRR.map (refineCell 2 11 false)

private def t4RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h4RRRRRRRL : Pass 4 x4RRRRRRRL :=
  ⟨t4RRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRR := x4RRRRRRR.map (refineCell 2 11 true)
private def x4RRRRRRRRL := x4RRRRRRRR.map (refineCell 2 12 false)

private def t4RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h4RRRRRRRRL : Pass 4 x4RRRRRRRRL :=
  ⟨t4RRRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRRR := x4RRRRRRRR.map (refineCell 2 12 true)
private def x4RRRRRRRRRL := x4RRRRRRRRR.map (refineCell 2 13 false)

private def t4RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h4RRRRRRRRRL : Pass 4 x4RRRRRRRRRL :=
  ⟨t4RRRRRRRRRL, by decide +kernel⟩
private def x4RRRRRRRRRR := x4RRRRRRRRR.map (refineCell 2 13 true)

private def t4RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 7))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 8))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 7) (.test 5 2 (.move ⟨8,3,6,60,76⟩ 7) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

private theorem h4RRRRRRRRRR : Pass 4 x4RRRRRRRRRR :=
  ⟨t4RRRRRRRRRR, by decide +kernel⟩

theorem checked19_4 : Covered 19 family19 4 5 :=
  sole (branch 2 4 h4L (branch 2 5 h4RL (branch 2 6 h4RRL (branch 2 7 h4RRRL (branch 2 8 h4RRRRL (branch 2 9 h4RRRRRL (branch 2 10 h4RRRRRRL (branch 2 11 h4RRRRRRRL (branch 2 12 h4RRRRRRRRL (branch 2 13 h4RRRRRRRRRL h4RRRRRRRRRR))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_4
