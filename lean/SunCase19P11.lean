import SunFamily19

/-! # All cases at the anchor site 11 for length 19 -/
namespace SunAdjust19
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x11L := (start family19.fields).map (refineCell 2 4 false)

private def t11L : Tree := .keep

private theorem h11L : Pass 11 x11L :=
  ⟨t11L, by decide +kernel⟩
private def x11R := (start family19.fields).map (refineCell 2 4 true)
private def x11RL := x11R.map (refineCell 2 5 false)

private def t11RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨5,2,6,60,76⟩ 9))) (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

private theorem h11RL : Pass 11 x11RL :=
  ⟨t11RL, by decide +kernel⟩
private def x11RR := x11R.map (refineCell 2 5 true)
private def x11RRL := x11RR.map (refineCell 2 6 false)

private def t11RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11)))))))

private theorem h11RRL : Pass 11 x11RRL :=
  ⟨t11RRL, by decide +kernel⟩
private def x11RRR := x11RR.map (refineCell 2 6 true)
private def x11RRRL := x11RRR.map (refineCell 2 7 false)

private def t11RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

private theorem h11RRRL : Pass 11 x11RRRL :=
  ⟨t11RRRL, by decide +kernel⟩
private def x11RRRR := x11RRR.map (refineCell 2 7 true)
private def x11RRRRL := x11RRRR.map (refineCell 2 8 false)

private def t11RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

private theorem h11RRRRL : Pass 11 x11RRRRL :=
  ⟨t11RRRRL, by decide +kernel⟩
private def x11RRRRR := x11RRRR.map (refineCell 2 8 true)
private def x11RRRRRL := x11RRRRR.map (refineCell 2 9 false)

private def t11RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

private theorem h11RRRRRL : Pass 11 x11RRRRRL :=
  ⟨t11RRRRRL, by decide +kernel⟩
private def x11RRRRRR := x11RRRRR.map (refineCell 2 9 true)
private def x11RRRRRRL := x11RRRRRR.map (refineCell 2 10 false)

private def t11RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

private theorem h11RRRRRRL : Pass 11 x11RRRRRRL :=
  ⟨t11RRRRRRL, by decide +kernel⟩
private def x11RRRRRRR := x11RRRRRR.map (refineCell 2 10 true)
private def x11RRRRRRRL := x11RRRRRRR.map (refineCell 2 11 false)

private def t11RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h11RRRRRRRL : Pass 11 x11RRRRRRRL :=
  ⟨t11RRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRR := x11RRRRRRR.map (refineCell 2 11 true)
private def x11RRRRRRRRL := x11RRRRRRRR.map (refineCell 2 12 false)

private def t11RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h11RRRRRRRRL : Pass 11 x11RRRRRRRRL :=
  ⟨t11RRRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRRR := x11RRRRRRRR.map (refineCell 2 12 true)
private def x11RRRRRRRRRL := x11RRRRRRRRR.map (refineCell 2 13 false)

private def t11RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h11RRRRRRRRRL : Pass 11 x11RRRRRRRRRL :=
  ⟨t11RRRRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRRRR := x11RRRRRRRRR.map (refineCell 2 13 true)
private def x11RRRRRRRRRRL := x11RRRRRRRRRR.map (refineCell 2 14 false)

private def t11RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

private theorem h11RRRRRRRRRRL : Pass 11 x11RRRRRRRRRRL :=
  ⟨t11RRRRRRRRRRL, by decide +kernel⟩
private def x11RRRRRRRRRRR := x11RRRRRRRRRR.map (refineCell 2 14 true)

private def t11RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

private theorem h11RRRRRRRRRRR : Pass 11 x11RRRRRRRRRRR :=
  ⟨t11RRRRRRRRRRR, by decide +kernel⟩

theorem checked19_11 : Covered 19 family19 11 12 :=
  sole (branch 2 4 h11L (branch 2 5 h11RL (branch 2 6 h11RRL (branch 2 7 h11RRRL (branch 2 8 h11RRRRL (branch 2 9 h11RRRRRL (branch 2 10 h11RRRRRRL (branch 2 11 h11RRRRRRRL (branch 2 12 h11RRRRRRRRL (branch 2 13 h11RRRRRRRRRL (branch 2 14 h11RRRRRRRRRRL h11RRRRRRRRRRR)))))))))))

end SunAdjust19
#print axioms SunAdjust19.checked19_11
