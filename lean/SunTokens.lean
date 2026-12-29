import SunCycles

/-!
# Seven divisor families, each in both orientations

A digit selects a family and an orientation. Values outside the first
six families select the seventh one. There is no unchecked case.
-/
namespace SunTail

structure Token where
  X : ℕ
  U : ℕ
  V : ℕ
  B : ℕ

def token : ℕ → Token
  | 0 => ⟨12239,7557839575607524898154147188,536870912,8115168451412209692269448234270720000⟩
  | 1 => ⟨20537,1668613932276986016475590938,4294967296,14333284537559227508423960517672960000⟩
  | 2 => ⟨212497,202717054428064000855051,576460752303423488,233716851400671639137360109146996736000000⟩
  | 3 => ⟨29181,7557839575607524898154147188,34359738368,519370780890381420305244686993326080000⟩
  | 4 => ⟨6577,7557839575607524898154147188,67108864,1014396056426526211533681029283840000⟩
  | 5 => ⟨76541,5071080120493042583023606419540,17592186044416,178422769851706222916581411781817139200000000⟩
  | _ => ⟨781,7557839575607524898154147188,131072,1981242297708059006901720760320000⟩

theorem token_ok (c : ℕ) : SunCycle.Base (token c).X (token c).U (token c).V (token c).B := by
  unfold token
  split
  · exact SunCycle.row2
  · exact SunCycle.row21
  · exact SunCycle.row25
  · exact SunCycle.row38
  · exact SunCycle.row90
  · exact SunCycle.row94
  · exact SunCycle.row97

def tile (c : ℕ) : Token :=
  let r := token (c/2)
  if c%2 = 0 then r else ⟨r.X,r.V,2*r.U,r.B⟩

theorem tile_ok {k G c t : ℕ} (kt : k ≤ 2^t) (dv : (tile c).B * 2^t ∣ G) :
    Net k G (tile c).X (tile c).U (tile c).V := by
  have h := token_ok (c/2)
  by_cases b : c%2 = 0 <;> simp only [tile,b,↓reduceIte] at dv ⊢
  · exact h.direct kt dv
  · exact h.reflected kt dv

end SunTail
#print axioms SunTail.tile_ok
