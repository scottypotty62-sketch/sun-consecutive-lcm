import SunFamily21

/-! # All cases at the anchor site 19 for length 21 -/
namespace SunAdjust21
open SunAdjust
set_option maxHeartbeats 36000000
set_option maxRecDepth 14000
set_option Elab.async false
private def x19L := (start family21.fields).map (refineCell 2 4 false)

private def t19L : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 49 10 6)) (.test 13 1 .keep (.move 11 10 7)))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 12 7)) (.test 11 2 (.test 13 1 .keep (.move 7 11 7)) (.move 3 13 7))))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 12 7))) (.test 11 2 (.test 13 1 .keep (.move 5 12 7)) (.test 13 1 (.test 17 1 .keep (.move 5 12 7)) (.move 5 12 7)))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 5 12 7)) (.move 11 11 7)) (.move 7 11 7))))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 13 10 7))) (.test 11 2 (.test 13 1 .keep (.move 21 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 12 7)) (.move 3 13 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 12 7))) (.test 11 2 (.test 13 1 .keep (.move 5 12 7)) (.move 33 10 6))) (.test 7 2 (.test 11 1 (.test 13 1 .keep (.move 5 12 7)) (.move 11 11 7)) (.move 7 11 7))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 9 11 7))) (.test 11 2 (.test 13 1 .keep (.move 9 10 7)) (.move 33 10 6))))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.test 11 1 (.test 13 1 .keep (.move 7 12 7)) (.move 3 13 7)))) (.test 7 1 (.test 11 1 (.test 13 1 .keep (.test 17 1 .keep (.move 5 12 7))) (.test 11 2 (.test 13 1 .keep (.move 5 12 7)) (.move 33 10 6))) (.move 9 11 7))))))))

private theorem h19L : Pass 19 x19L :=
  ⟨t19L, by decide +kernel⟩
private def x19R := (start family21.fields).map (refineCell 2 4 true)
private def x19RL := x19R.map (refineCell 2 5 false)

private def t19RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 .keep (.move 2 15 7))) (.test 5 2 (.test 7 1 .keep (.test 7 2 .keep (.move 2 15 7))) (.move 2 14 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move 21 10 7)) (.test 5 2 (.move 15 10 7) (.move 2 14 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 2 14 7)))))))

private theorem h19RL : Pass 19 x19RL :=
  ⟨t19RL, by decide +kernel⟩
private def x19RR := x19R.map (refineCell 2 5 true)
private def x19RRL := x19RR.map (refineCell 2 6 false)

private def t19RRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 .keep (.move 2 15 7)) (.move 11 10 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 10 10 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 15 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 15 7))) (.move 6 11 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 4 13 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 4 13 7)))))))

private theorem h19RRL : Pass 19 x19RRL :=
  ⟨t19RRL, by decide +kernel⟩
private def x19RRR := x19RR.map (refineCell 2 6 true)
private def x19RRRL := x19RRR.map (refineCell 2 7 false)

private def t19RRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 14 10 7)) (.test 11 1 (.test 13 1 .keep (.move 2 15 7)) (.move 11 10 7)))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 12 7))) (.test 7 1 (.test 11 1 (.test 13 1 (.test 17 1 .keep (.move 2 15 7)) (.move 2 15 7)) (.move 2 15 7)) (.move 7 11 7)))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 9 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 12 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move 2 15 7) (.move 14 10 7)) (.test 5 2 (.move 10 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 12 10 7) (.test 5 2 (.move 10 10 7) (.move 9 11 7))) (.test 5 1 (.move 9 10 7) (.test 5 2 (.move 9 10 7) (.move 16 11 7)))))))

private theorem h19RRRL : Pass 19 x19RRRL :=
  ⟨t19RRRL, by decide +kernel⟩
private def x19RRRR := x19RRR.map (refineCell 2 7 true)
private def x19RRRRL := x19RRRR.map (refineCell 2 8 false)

private def t19RRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 .keep (.move 11 10 7))) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 8 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 12 7))) (.move 8 11 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 8 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h19RRRRL : Pass 19 x19RRRRL :=
  ⟨t19RRRRL, by decide +kernel⟩
private def x19RRRRR := x19RRRR.map (refineCell 2 8 true)
private def x19RRRRRL := x19RRRRR.map (refineCell 2 9 false)

private def t19RRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 16 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 8 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 10 10 7)) (.move 4 12 7))) (.move 8 11 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 8 10 7)) (.test 7 2 (.test 11 1 .keep (.move 8 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7))) (.test 5 1 (.move 8 10 7) (.test 5 2 (.move 8 10 7) (.move 32 10 7)))))))

private theorem h19RRRRRL : Pass 19 x19RRRRRL :=
  ⟨t19RRRRRL, by decide +kernel⟩
private def x19RRRRRR := x19RRRRR.map (refineCell 2 9 true)
private def x19RRRRRRL := x19RRRRRR.map (refineCell 2 10 false)

private def t19RRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 72 10 6) (.test 7 2 (.move 42 10 6) (.move 64 10 6)))))))))

private theorem h19RRRRRRL : Pass 19 x19RRRRRRL :=
  ⟨t19RRRRRRL, by decide +kernel⟩
private def x19RRRRRRR := x19RRRRRR.map (refineCell 2 10 true)
private def x19RRRRRRRL := x19RRRRRRR.map (refineCell 2 11 false)

private def t19RRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 128 10 6)))))))))

private theorem h19RRRRRRRL : Pass 19 x19RRRRRRRL :=
  ⟨t19RRRRRRRL, by decide +kernel⟩
private def x19RRRRRRRR := x19RRRRRRR.map (refineCell 2 11 true)
private def x19RRRRRRRRL := x19RRRRRRRR.map (refineCell 2 12 false)

private def t19RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h19RRRRRRRRL : Pass 19 x19RRRRRRRRL :=
  ⟨t19RRRRRRRRL, by decide +kernel⟩
private def x19RRRRRRRRR := x19RRRRRRRR.map (refineCell 2 12 true)
private def x19RRRRRRRRRL := x19RRRRRRRRR.map (refineCell 2 13 false)

private def t19RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5)))))))))

private theorem h19RRRRRRRRRL : Pass 19 x19RRRRRRRRRL :=
  ⟨t19RRRRRRRRRL, by decide +kernel⟩
private def x19RRRRRRRRRR := x19RRRRRRRRR.map (refineCell 2 13 true)

private def t19RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1152 10 5))))))))) (.test 2 15 (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5))))))))) (.test 3 2 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 32 10 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 10 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 4 12 7))) (.move 32 10 7))) (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move 9 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.test 5 2 (.test 7 1 (.test 11 1 .keep (.move 32 10 7)) (.test 7 2 (.test 11 1 .keep (.move 32 10 7)) (.move 2 15 7))) (.move 4 12 7))) (.test 3 4 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 3 13 7))) (.test 3 5 (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.move 9 11 7))) (.test 5 1 (.move 32 10 7) (.test 5 2 (.move 32 10 7) (.test 7 1 (.move 64 10 6) (.test 7 2 (.move 42 10 6) (.move 1024 10 5)))))))))))

private theorem h19RRRRRRRRRR : Pass 19 x19RRRRRRRRRR :=
  ⟨t19RRRRRRRRRR, by decide +kernel⟩

theorem checked21_19 : Covered 21 family21 19 20 :=
  sole (branch 2 4 h19L (branch 2 5 h19RL (branch 2 6 h19RRL (branch 2 7 h19RRRL (branch 2 8 h19RRRRL (branch 2 9 h19RRRRRL (branch 2 10 h19RRRRRRL (branch 2 11 h19RRRRRRRL (branch 2 12 h19RRRRRRRRL (branch 2 13 h19RRRRRRRRRL h19RRRRRRRRRR))))))))))

end SunAdjust21
#print axioms SunAdjust21.checked21_19
