import SunFamily19

/-! # All cases at the anchor site 7 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x7L := (start family19.fields).map (refineCell 2 4 false)

private def t7L : Tree := .keep

private theorem h7L : Pass 7 x7L :=
  ⟨t7L, by decide +kernel⟩
private def x7R := (start family19.fields).map (refineCell 2 4 true)
private def x7RL := x7R.map (refineCell 2 5 false)

private def t7RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨5,2,6,60,76⟩ 9))) (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

private theorem h7RL : Pass 7 x7RL :=
  ⟨t7RL, by decide +kernel⟩
private def x7RR := x7R.map (refineCell 2 5 true)
private def x7RRL := x7RR.map (refineCell 2 6 false)

private def t7RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7)))))))

private theorem h7RRL : Pass 7 x7RRL :=
  ⟨t7RRL, by decide +kernel⟩
private def x7RRR := x7RR.map (refineCell 2 6 true)
private def x7RRRL := x7RRR.map (refineCell 2 7 false)

private def t7RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

private theorem h7RRRL : Pass 7 x7RRRL :=
  ⟨t7RRRL, by decide +kernel⟩
private def x7RRRR := x7RRR.map (refineCell 2 7 true)
private def x7RRRRL := x7RRRR.map (refineCell 2 8 false)

private def t7RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h7RRRRL : Pass 7 x7RRRRL :=
  ⟨t7RRRRL, by decide +kernel⟩
private def x7RRRRR := x7RRRR.map (refineCell 2 8 true)
private def x7RRRRRL := x7RRRRR.map (refineCell 2 9 false)

private def t7RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h7RRRRRL : Pass 7 x7RRRRRL :=
  ⟨t7RRRRRL, by decide +kernel⟩
private def x7RRRRRR := x7RRRRR.map (refineCell 2 9 true)
private def x7RRRRRRL := x7RRRRRR.map (refineCell 2 10 false)

private def t7RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h7RRRRRRL : Pass 7 x7RRRRRRL :=
  ⟨t7RRRRRRL, by decide +kernel⟩
private def x7RRRRRRR := x7RRRRRR.map (refineCell 2 10 true)
private def x7RRRRRRRL := x7RRRRRRR.map (refineCell 2 11 false)

private def t7RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h7RRRRRRRL : Pass 7 x7RRRRRRRL :=
  ⟨t7RRRRRRRL, by decide +kernel⟩
private def x7RRRRRRRR := x7RRRRRRR.map (refineCell 2 11 true)
private def x7RRRRRRRRL := x7RRRRRRRR.map (refineCell 2 12 false)

private def t7RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h7RRRRRRRRL : Pass 7 x7RRRRRRRRL :=
  ⟨t7RRRRRRRRL, by decide +kernel⟩
private def x7RRRRRRRRR := x7RRRRRRRR.map (refineCell 2 12 true)
private def x7RRRRRRRRRL := x7RRRRRRRRR.map (refineCell 2 13 false)

private def t7RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h7RRRRRRRRRL : Pass 7 x7RRRRRRRRRL :=
  ⟨t7RRRRRRRRRL, by decide +kernel⟩
private def x7RRRRRRRRRR := x7RRRRRRRRR.map (refineCell 2 13 true)
private def x7RRRRRRRRRRL := x7RRRRRRRRRR.map (refineCell 2 14 false)

private def t7RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h7RRRRRRRRRRL : Pass 7 x7RRRRRRRRRRL :=
  ⟨t7RRRRRRRRRRL, by decide +kernel⟩
private def x7RRRRRRRRRRR := x7RRRRRRRRRR.map (refineCell 2 14 true)

private def t7RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

private theorem h7RRRRRRRRRRR : Pass 7 x7RRRRRRRRRRR :=
  ⟨t7RRRRRRRRRRR, by decide +kernel⟩

theorem checked19_7 : Covered 19 family19 7 8 :=
  sole (branch 2 4 h7L (branch 2 5 h7RL (branch 2 6 h7RRL (branch 2 7 h7RRRL (branch 2 8 h7RRRRL (branch 2 9 h7RRRRRL (branch 2 10 h7RRRRRRL (branch 2 11 h7RRRRRRRL (branch 2 12 h7RRRRRRRRL (branch 2 13 h7RRRRRRRRRL (branch 2 14 h7RRRRRRRRRRL h7RRRRRRRRRRR)))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_7
