import SunFamily19

/-! # All cases at the anchor site 13 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x13L := (start family19.fields).map (refineCell 2 4 false)

private def t13L : Tree := .keep

private theorem h13L : Pass 13 x13L :=
  ⟨t13L, by decide +kernel⟩
private def x13R := (start family19.fields).map (refineCell 2 4 true)
private def x13RL := x13R.map (refineCell 2 5 false)

private def t13RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 11)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 12) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 12) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

private theorem h13RL : Pass 13 x13RL :=
  ⟨t13RL, by decide +kernel⟩
private def x13RR := x13R.map (refineCell 2 5 true)
private def x13RRL := x13RR.map (refineCell 2 6 false)

private def t13RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 10)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 12))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 12)))))))

private theorem h13RRL : Pass 13 x13RRL :=
  ⟨t13RRL, by decide +kernel⟩
private def x13RRR := x13RR.map (refineCell 2 6 true)
private def x13RRRL := x13RRR.map (refineCell 2 7 false)

private def t13RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 10)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

private theorem h13RRRL : Pass 13 x13RRRL :=
  ⟨t13RRRL, by decide +kernel⟩
private def x13RRRR := x13RRR.map (refineCell 2 7 true)
private def x13RRRRL := x13RRRR.map (refineCell 2 8 false)

private def t13RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h13RRRRL : Pass 13 x13RRRRL :=
  ⟨t13RRRRL, by decide +kernel⟩
private def x13RRRRR := x13RRRR.map (refineCell 2 8 true)
private def x13RRRRRL := x13RRRRR.map (refineCell 2 9 false)

private def t13RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h13RRRRRL : Pass 13 x13RRRRRL :=
  ⟨t13RRRRRL, by decide +kernel⟩
private def x13RRRRRR := x13RRRRR.map (refineCell 2 9 true)
private def x13RRRRRRL := x13RRRRRR.map (refineCell 2 10 false)

private def t13RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h13RRRRRRL : Pass 13 x13RRRRRRL :=
  ⟨t13RRRRRRL, by decide +kernel⟩
private def x13RRRRRRR := x13RRRRRR.map (refineCell 2 10 true)
private def x13RRRRRRRL := x13RRRRRRR.map (refineCell 2 11 false)

private def t13RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h13RRRRRRRL : Pass 13 x13RRRRRRRL :=
  ⟨t13RRRRRRRL, by decide +kernel⟩
private def x13RRRRRRRR := x13RRRRRRR.map (refineCell 2 11 true)
private def x13RRRRRRRRL := x13RRRRRRRR.map (refineCell 2 12 false)

private def t13RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h13RRRRRRRRL : Pass 13 x13RRRRRRRRL :=
  ⟨t13RRRRRRRRL, by decide +kernel⟩
private def x13RRRRRRRRR := x13RRRRRRRR.map (refineCell 2 12 true)
private def x13RRRRRRRRRL := x13RRRRRRRRR.map (refineCell 2 13 false)

private def t13RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h13RRRRRRRRRL : Pass 13 x13RRRRRRRRRL :=
  ⟨t13RRRRRRRRRL, by decide +kernel⟩
private def x13RRRRRRRRRR := x13RRRRRRRRR.map (refineCell 2 13 true)
private def x13RRRRRRRRRRL := x13RRRRRRRRRR.map (refineCell 2 14 false)

private def t13RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h13RRRRRRRRRRL : Pass 13 x13RRRRRRRRRRL :=
  ⟨t13RRRRRRRRRRL, by decide +kernel⟩
private def x13RRRRRRRRRRR := x13RRRRRRRRRR.map (refineCell 2 14 true)

private def t13RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

private theorem h13RRRRRRRRRRR : Pass 13 x13RRRRRRRRRRR :=
  ⟨t13RRRRRRRRRRR, by decide +kernel⟩

theorem checked19_13 : Covered 19 family19 13 14 :=
  sole (branch 2 4 h13L (branch 2 5 h13RL (branch 2 6 h13RRL (branch 2 7 h13RRRL (branch 2 8 h13RRRRL (branch 2 9 h13RRRRRL (branch 2 10 h13RRRRRRL (branch 2 11 h13RRRRRRRL (branch 2 12 h13RRRRRRRRL (branch 2 13 h13RRRRRRRRRL (branch 2 14 h13RRRRRRRRRRL h13RRRRRRRRRRR)))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_13
