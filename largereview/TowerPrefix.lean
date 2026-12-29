import TowerBands
import Mathlib.Data.Nat.Choose.Basic

/-!
# A single factorial covering the initial 44 rungs

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The divisibility is a closed statement by kernel reduction.
-/

namespace SunTower

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem start_packed : U 44 * V 44 ∣ Nat.factorial 2570 := by
  apply Nat.dvd_of_mod_eq_zero
  decide +kernel

#print axioms SunTower.start_packed
end SunTower
