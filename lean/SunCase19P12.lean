import SunFamily19

/-! # All cases at the anchor site 12 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x12L := (start family19.fields).map (refineCell 2 4 false)

private def t12L : Tree := .keep

private theorem h12L : Pass 12 x12L :=
  ⟨t12L, by decide +kernel⟩
private def x12R := (start family19.fields).map (refineCell 2 4 true)
private def x12RL := x12R.map (refineCell 2 5 false)

private def t12RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 12)) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,6,60,76⟩ 9)) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

private theorem h12RL : Pass 12 x12RL :=
  ⟨t12RL, by decide +kernel⟩
private def x12RR := x12R.map (refineCell 2 5 true)
private def x12RRL := x12RR.map (refineCell 2 6 false)

private def t12RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 12)) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11)))))))

private theorem h12RRL : Pass 12 x12RRL :=
  ⟨t12RRL, by decide +kernel⟩
private def x12RRR := x12RR.map (refineCell 2 6 true)
private def x12RRRL := x12RRR.map (refineCell 2 7 false)

private def t12RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨4,3,6,60,76⟩ 11) (.move ⟨1,1,7,75,82⟩ 12)) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

private theorem h12RRRL : Pass 12 x12RRRL :=
  ⟨t12RRRL, by decide +kernel⟩
private def x12RRRR := x12RRR.map (refineCell 2 7 true)
private def x12RRRRL := x12RRRR.map (refineCell 2 8 false)

private def t12RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h12RRRRL : Pass 12 x12RRRRL :=
  ⟨t12RRRRL, by decide +kernel⟩
private def x12RRRRR := x12RRRR.map (refineCell 2 8 true)
private def x12RRRRRL := x12RRRRR.map (refineCell 2 9 false)

private def t12RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h12RRRRRL : Pass 12 x12RRRRRL :=
  ⟨t12RRRRRL, by decide +kernel⟩
private def x12RRRRRR := x12RRRRR.map (refineCell 2 9 true)
private def x12RRRRRRL := x12RRRRRR.map (refineCell 2 10 false)

private def t12RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h12RRRRRRL : Pass 12 x12RRRRRRL :=
  ⟨t12RRRRRRL, by decide +kernel⟩
private def x12RRRRRRR := x12RRRRRR.map (refineCell 2 10 true)
private def x12RRRRRRRL := x12RRRRRRR.map (refineCell 2 11 false)

private def t12RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h12RRRRRRRL : Pass 12 x12RRRRRRRL :=
  ⟨t12RRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRR := x12RRRRRRR.map (refineCell 2 11 true)
private def x12RRRRRRRRL := x12RRRRRRRR.map (refineCell 2 12 false)

private def t12RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h12RRRRRRRRL : Pass 12 x12RRRRRRRRL :=
  ⟨t12RRRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRRR := x12RRRRRRRR.map (refineCell 2 12 true)
private def x12RRRRRRRRRL := x12RRRRRRRRR.map (refineCell 2 13 false)

private def t12RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h12RRRRRRRRRL : Pass 12 x12RRRRRRRRRL :=
  ⟨t12RRRRRRRRRL, by decide +kernel⟩
private def x12RRRRRRRRRR := x12RRRRRRRRR.map (refineCell 2 13 true)

private def t12RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

private theorem h12RRRRRRRRRR : Pass 12 x12RRRRRRRRRR :=
  ⟨t12RRRRRRRRRR, by decide +kernel⟩

theorem checked19_12 : Covered 19 family19 12 13 :=
  sole (branch 2 4 h12L (branch 2 5 h12RL (branch 2 6 h12RRL (branch 2 7 h12RRRL (branch 2 8 h12RRRRL (branch 2 9 h12RRRRRL (branch 2 10 h12RRRRRRL (branch 2 11 h12RRRRRRRL (branch 2 12 h12RRRRRRRRL (branch 2 13 h12RRRRRRRRRL h12RRRRRRRRRR))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_12
