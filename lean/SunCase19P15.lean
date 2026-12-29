import SunFamily19

/-! # All cases at the anchor site 15 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x15L := (start family19.fields).map (refineCell 2 4 false)

private def t15L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move ⟨7,3,6,60,76⟩ 12))))) (.test 3 5 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,5,60,74⟩ 11))))) (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.test 7 2 .keep (.move ⟨3,1,5,60,74⟩ 11)))))))))

private theorem h15L : Pass 15 x15L :=
  ⟨t15L, by decide +kernel⟩
private def x15R := (start family19.fields).map (refineCell 2 4 true)
private def x15RL := x15R.map (refineCell 2 5 false)

private def t15RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 11)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨3,2,6,60,76⟩ 12)))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 7 2 (.move ⟨7,3,6,60,76⟩ 12) (.move ⟨2,1,6,60,76⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨5,2,6,60,76⟩ 11) (.test 7 2 (.move ⟨5,2,6,60,76⟩ 11) (.move ⟨2,1,6,60,76⟩ 12))) (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,5,60,74⟩ 10)) (.test 7 2 (.move ⟨7,3,6,60,76⟩ 12) (.move ⟨2,1,6,60,76⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨5,2,6,60,76⟩ 11) (.test 7 2 (.move ⟨5,2,6,60,76⟩ 11) (.move ⟨2,1,6,60,76⟩ 12))) (.move ⟨2,1,6,60,76⟩ 12))) (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,1,5,60,74⟩ 10)) (.test 7 2 (.move ⟨7,3,6,60,76⟩ 12) (.move ⟨2,1,6,60,76⟩ 12))) (.test 5 2 (.test 7 1 (.move ⟨5,2,6,60,76⟩ 11) (.test 7 2 (.move ⟨5,2,6,60,76⟩ 11) (.move ⟨2,1,6,60,76⟩ 12))) (.move ⟨2,1,6,60,76⟩ 12)))))))

private theorem h15RL : Pass 15 x15RL :=
  ⟨t15RL, by decide +kernel⟩
private def x15RR := x15R.map (refineCell 2 5 true)
private def x15RRL := x15RR.map (refineCell 2 6 false)

private def t15RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 12)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,2,6,60,76⟩ 13))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨5,1,5,60,74⟩ 10))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.move ⟨4,3,6,60,76⟩ 14))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.move ⟨4,3,6,60,76⟩ 14)))))))

private theorem h15RRL : Pass 15 x15RRL :=
  ⟨t15RRL, by decide +kernel⟩
private def x15RRR := x15RR.map (refineCell 2 6 true)
private def x15RRRL := x15RRR.map (refineCell 2 7 false)

private def t15RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 12)))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.move ⟨8,3,6,60,76⟩ 11)))))))

private theorem h15RRRL : Pass 15 x15RRRL :=
  ⟨t15RRRL, by decide +kernel⟩
private def x15RRRR := x15RRR.map (refineCell 2 7 true)
private def x15RRRRL := x15RRRR.map (refineCell 2 8 false)

private def t15RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h15RRRRL : Pass 15 x15RRRRL :=
  ⟨t15RRRRL, by decide +kernel⟩
private def x15RRRRR := x15RRRR.map (refineCell 2 8 true)
private def x15RRRRRL := x15RRRRR.map (refineCell 2 9 false)

private def t15RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h15RRRRRL : Pass 15 x15RRRRRL :=
  ⟨t15RRRRRL, by decide +kernel⟩
private def x15RRRRRR := x15RRRRR.map (refineCell 2 9 true)
private def x15RRRRRRL := x15RRRRRR.map (refineCell 2 10 false)

private def t15RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h15RRRRRRL : Pass 15 x15RRRRRRL :=
  ⟨t15RRRRRRL, by decide +kernel⟩
private def x15RRRRRRR := x15RRRRRR.map (refineCell 2 10 true)
private def x15RRRRRRRL := x15RRRRRRR.map (refineCell 2 11 false)

private def t15RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h15RRRRRRRL : Pass 15 x15RRRRRRRL :=
  ⟨t15RRRRRRRL, by decide +kernel⟩
private def x15RRRRRRRR := x15RRRRRRR.map (refineCell 2 11 true)
private def x15RRRRRRRRL := x15RRRRRRRR.map (refineCell 2 12 false)

private def t15RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h15RRRRRRRRL : Pass 15 x15RRRRRRRRL :=
  ⟨t15RRRRRRRRL, by decide +kernel⟩
private def x15RRRRRRRRR := x15RRRRRRRR.map (refineCell 2 12 true)
private def x15RRRRRRRRRL := x15RRRRRRRRR.map (refineCell 2 13 false)

private def t15RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h15RRRRRRRRRL : Pass 15 x15RRRRRRRRRL :=
  ⟨t15RRRRRRRRRL, by decide +kernel⟩
private def x15RRRRRRRRRR := x15RRRRRRRRR.map (refineCell 2 13 true)
private def x15RRRRRRRRRRL := x15RRRRRRRRRR.map (refineCell 2 14 false)

private def t15RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h15RRRRRRRRRRL : Pass 15 x15RRRRRRRRRRL :=
  ⟨t15RRRRRRRRRRL, by decide +kernel⟩
private def x15RRRRRRRRRRR := x15RRRRRRRRRR.map (refineCell 2 14 true)
private def x15RRRRRRRRRRRL := x15RRRRRRRRRRR.map (refineCell 2 15 false)

private def t15RRRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h15RRRRRRRRRRRL : Pass 15 x15RRRRRRRRRRRL :=
  ⟨t15RRRRRRRRRRRL, by decide +kernel⟩
private def x15RRRRRRRRRRRR := x15RRRRRRRRRRR.map (refineCell 2 15 true)

private def t15RRRRRRRRRRRR : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨2,1,6,60,76⟩ 12))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨4,1,5,60,74⟩ 11))) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 10))))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 5 2 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 12) (.test 7 2 (.move ⟨2,1,6,60,76⟩ 12) (.move ⟨3,1,5,60,74⟩ 11))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h15RRRRRRRRRRRR : Pass 15 x15RRRRRRRRRRRR :=
  ⟨t15RRRRRRRRRRRR, by decide +kernel⟩

theorem checked19_15 : Covered 19 family19 15 16 :=
  sole (branch 2 4 h15L (branch 2 5 h15RL (branch 2 6 h15RRL (branch 2 7 h15RRRL (branch 2 8 h15RRRRL (branch 2 9 h15RRRRRL (branch 2 10 h15RRRRRRL (branch 2 11 h15RRRRRRRL (branch 2 12 h15RRRRRRRRL (branch 2 13 h15RRRRRRRRRL (branch 2 14 h15RRRRRRRRRRL (branch 2 15 h15RRRRRRRRRRRL h15RRRRRRRRRRRR))))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_15
