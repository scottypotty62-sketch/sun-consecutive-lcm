import MidDigital
import SunCycle025

/-!
# Low precision at every length from 301 to 4095

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
We reuse cyclic row 25 with twelve extra powers of two.
-/

namespace SunMid

theorem low_net {k : ℕ} (hk : 301 ≤ k) (up : k < 4096) :
    Low k (SunExact.G k) := by
  refine ⟨202717054428064000855051,576460752303423488,by decide,by decide,?_⟩
  apply SunCycle.row25.direct (t:=12) (by omega)
  apply dvd_trans _ (base_factorial hk)
  decide +kernel

#print axioms SunMid.low_net
end SunMid
