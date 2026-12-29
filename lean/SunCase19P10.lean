import SunFamily19

/-! # All cases at the anchor site 10 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x10L := (start family19.fields).map (refineCell 2 4 false)

private def t10L : Tree := .keep

private theorem h10L : Pass 10 x10L :=
  ⟨t10L, by decide +kernel⟩
private def x10R := (start family19.fields).map (refineCell 2 4 true)
private def x10RL := x10R.map (refineCell 2 5 false)

private def t10RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

private theorem h10RL : Pass 10 x10RL :=
  ⟨t10RL, by decide +kernel⟩
private def x10RR := x10R.map (refineCell 2 5 true)
private def x10RRL := x10RR.map (refineCell 2 6 false)

private def t10RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11)))))))

private theorem h10RRL : Pass 10 x10RRL :=
  ⟨t10RRL, by decide +kernel⟩
private def x10RRR := x10RR.map (refineCell 2 6 true)
private def x10RRRL := x10RRR.map (refineCell 2 7 false)

private def t10RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

private theorem h10RRRL : Pass 10 x10RRRL :=
  ⟨t10RRRL, by decide +kernel⟩
private def x10RRRR := x10RRR.map (refineCell 2 7 true)
private def x10RRRRL := x10RRRR.map (refineCell 2 8 false)

private def t10RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h10RRRRL : Pass 10 x10RRRRL :=
  ⟨t10RRRRL, by decide +kernel⟩
private def x10RRRRR := x10RRRR.map (refineCell 2 8 true)
private def x10RRRRRL := x10RRRRR.map (refineCell 2 9 false)

private def t10RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h10RRRRRL : Pass 10 x10RRRRRL :=
  ⟨t10RRRRRL, by decide +kernel⟩
private def x10RRRRRR := x10RRRRR.map (refineCell 2 9 true)
private def x10RRRRRRL := x10RRRRRR.map (refineCell 2 10 false)

private def t10RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h10RRRRRRL : Pass 10 x10RRRRRRL :=
  ⟨t10RRRRRRL, by decide +kernel⟩
private def x10RRRRRRR := x10RRRRRR.map (refineCell 2 10 true)
private def x10RRRRRRRL := x10RRRRRRR.map (refineCell 2 11 false)

private def t10RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h10RRRRRRRL : Pass 10 x10RRRRRRRL :=
  ⟨t10RRRRRRRL, by decide +kernel⟩
private def x10RRRRRRRR := x10RRRRRRR.map (refineCell 2 11 true)
private def x10RRRRRRRRL := x10RRRRRRRR.map (refineCell 2 12 false)

private def t10RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h10RRRRRRRRL : Pass 10 x10RRRRRRRRL :=
  ⟨t10RRRRRRRRL, by decide +kernel⟩
private def x10RRRRRRRRR := x10RRRRRRRR.map (refineCell 2 12 true)
private def x10RRRRRRRRRL := x10RRRRRRRRR.map (refineCell 2 13 false)

private def t10RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h10RRRRRRRRRL : Pass 10 x10RRRRRRRRRL :=
  ⟨t10RRRRRRRRRL, by decide +kernel⟩
private def x10RRRRRRRRRR := x10RRRRRRRRR.map (refineCell 2 13 true)

private def t10RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

private theorem h10RRRRRRRRRR : Pass 10 x10RRRRRRRRRR :=
  ⟨t10RRRRRRRRRR, by decide +kernel⟩

theorem checked19_10 : Covered 19 family19 10 11 :=
  sole (branch 2 4 h10L (branch 2 5 h10RL (branch 2 6 h10RRL (branch 2 7 h10RRRL (branch 2 8 h10RRRRL (branch 2 9 h10RRRRRL (branch 2 10 h10RRRRRRL (branch 2 11 h10RRRRRRRL (branch 2 12 h10RRRRRRRRL (branch 2 13 h10RRRRRRRRRL h10RRRRRRRRRR))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_10
