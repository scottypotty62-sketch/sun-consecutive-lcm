import SunFamily19

/-! # All cases at the anchor site 8 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x8L := (start family19.fields).map (refineCell 2 4 false)

private def t8L : Tree := .keep

private theorem h8L : Pass 8 x8L :=
  ⟨t8L, by decide +kernel⟩
private def x8R := (start family19.fields).map (refineCell 2 4 true)
private def x8RL := x8R.map (refineCell 2 5 false)

private def t8RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

private theorem h8RL : Pass 8 x8RL :=
  ⟨t8RL, by decide +kernel⟩
private def x8RR := x8R.map (refineCell 2 5 true)
private def x8RRL := x8RR.map (refineCell 2 6 false)

private def t8RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7)))))))

private theorem h8RRL : Pass 8 x8RRL :=
  ⟨t8RRL, by decide +kernel⟩
private def x8RRR := x8RR.map (refineCell 2 6 true)
private def x8RRRL := x8RRR.map (refineCell 2 7 false)

private def t8RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

private theorem h8RRRL : Pass 8 x8RRRL :=
  ⟨t8RRRL, by decide +kernel⟩
private def x8RRRR := x8RRR.map (refineCell 2 7 true)
private def x8RRRRL := x8RRRR.map (refineCell 2 8 false)

private def t8RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h8RRRRL : Pass 8 x8RRRRL :=
  ⟨t8RRRRL, by decide +kernel⟩
private def x8RRRRR := x8RRRR.map (refineCell 2 8 true)
private def x8RRRRRL := x8RRRRR.map (refineCell 2 9 false)

private def t8RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h8RRRRRL : Pass 8 x8RRRRRL :=
  ⟨t8RRRRRL, by decide +kernel⟩
private def x8RRRRRR := x8RRRRR.map (refineCell 2 9 true)
private def x8RRRRRRL := x8RRRRRR.map (refineCell 2 10 false)

private def t8RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h8RRRRRRL : Pass 8 x8RRRRRRL :=
  ⟨t8RRRRRRL, by decide +kernel⟩
private def x8RRRRRRR := x8RRRRRR.map (refineCell 2 10 true)
private def x8RRRRRRRL := x8RRRRRRR.map (refineCell 2 11 false)

private def t8RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h8RRRRRRRL : Pass 8 x8RRRRRRRL :=
  ⟨t8RRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRR := x8RRRRRRR.map (refineCell 2 11 true)
private def x8RRRRRRRRL := x8RRRRRRRR.map (refineCell 2 12 false)

private def t8RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h8RRRRRRRRL : Pass 8 x8RRRRRRRRL :=
  ⟨t8RRRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRRR := x8RRRRRRRR.map (refineCell 2 12 true)
private def x8RRRRRRRRRL := x8RRRRRRRRR.map (refineCell 2 13 false)

private def t8RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h8RRRRRRRRRL : Pass 8 x8RRRRRRRRRL :=
  ⟨t8RRRRRRRRRL, by decide +kernel⟩
private def x8RRRRRRRRRR := x8RRRRRRRRR.map (refineCell 2 13 true)

private def t8RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

private theorem h8RRRRRRRRRR : Pass 8 x8RRRRRRRRRR :=
  ⟨t8RRRRRRRRRR, by decide +kernel⟩

theorem checked19_8 : Covered 19 family19 8 9 :=
  sole (branch 2 4 h8L (branch 2 5 h8RL (branch 2 6 h8RRL (branch 2 7 h8RRRL (branch 2 8 h8RRRRL (branch 2 9 h8RRRRRL (branch 2 10 h8RRRRRRL (branch 2 11 h8RRRRRRRL (branch 2 12 h8RRRRRRRRL (branch 2 13 h8RRRRRRRRRL h8RRRRRRRRRR))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_8
