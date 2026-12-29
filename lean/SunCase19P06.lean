import SunFamily19

/-! # All cases at the anchor site 6 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x6L := (start family19.fields).map (refineCell 2 4 false)

private def t6L : Tree := .keep

private theorem h6L : Pass 6 x6L :=
  ⟨t6L, by decide +kernel⟩
private def x6R := (start family19.fields).map (refineCell 2 4 true)
private def x6RL := x6R.map (refineCell 2 5 false)

private def t6RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 6)) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,6,60,76⟩ 9)) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

private theorem h6RL : Pass 6 x6RL :=
  ⟨t6RL, by decide +kernel⟩
private def x6RR := x6R.map (refineCell 2 5 true)
private def x6RRL := x6RR.map (refineCell 2 6 false)

private def t6RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 6)) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7)))))))

private theorem h6RRL : Pass 6 x6RRL :=
  ⟨t6RRL, by decide +kernel⟩
private def x6RRR := x6RR.map (refineCell 2 6 true)
private def x6RRRL := x6RRR.map (refineCell 2 7 false)

private def t6RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨4,3,6,60,76⟩ 7) (.move ⟨1,1,7,75,82⟩ 6)) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

private theorem h6RRRL : Pass 6 x6RRRL :=
  ⟨t6RRRL, by decide +kernel⟩
private def x6RRRR := x6RRR.map (refineCell 2 7 true)
private def x6RRRRL := x6RRRR.map (refineCell 2 8 false)

private def t6RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h6RRRRL : Pass 6 x6RRRRL :=
  ⟨t6RRRRL, by decide +kernel⟩
private def x6RRRRR := x6RRRR.map (refineCell 2 8 true)
private def x6RRRRRL := x6RRRRR.map (refineCell 2 9 false)

private def t6RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h6RRRRRL : Pass 6 x6RRRRRL :=
  ⟨t6RRRRRL, by decide +kernel⟩
private def x6RRRRRR := x6RRRRR.map (refineCell 2 9 true)
private def x6RRRRRRL := x6RRRRRR.map (refineCell 2 10 false)

private def t6RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h6RRRRRRL : Pass 6 x6RRRRRRL :=
  ⟨t6RRRRRRL, by decide +kernel⟩
private def x6RRRRRRR := x6RRRRRR.map (refineCell 2 10 true)
private def x6RRRRRRRL := x6RRRRRRR.map (refineCell 2 11 false)

private def t6RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h6RRRRRRRL : Pass 6 x6RRRRRRRL :=
  ⟨t6RRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRR := x6RRRRRRR.map (refineCell 2 11 true)
private def x6RRRRRRRRL := x6RRRRRRRR.map (refineCell 2 12 false)

private def t6RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h6RRRRRRRRL : Pass 6 x6RRRRRRRRL :=
  ⟨t6RRRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRRR := x6RRRRRRRR.map (refineCell 2 12 true)
private def x6RRRRRRRRRL := x6RRRRRRRRR.map (refineCell 2 13 false)

private def t6RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h6RRRRRRRRRL : Pass 6 x6RRRRRRRRRL :=
  ⟨t6RRRRRRRRRL, by decide +kernel⟩
private def x6RRRRRRRRRR := x6RRRRRRRRR.map (refineCell 2 13 true)

private def t6RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

private theorem h6RRRRRRRRRR : Pass 6 x6RRRRRRRRRR :=
  ⟨t6RRRRRRRRRR, by decide +kernel⟩

theorem checked19_6 : Covered 19 family19 6 7 :=
  sole (branch 2 4 h6L (branch 2 5 h6RL (branch 2 6 h6RRL (branch 2 7 h6RRRL (branch 2 8 h6RRRRL (branch 2 9 h6RRRRRL (branch 2 10 h6RRRRRRL (branch 2 11 h6RRRRRRRL (branch 2 12 h6RRRRRRRRL (branch 2 13 h6RRRRRRRRRL h6RRRRRRRRRR))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_6
