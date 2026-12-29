import SunProfileSound
import SunArcs35

/-! Relative bounds for the common modulus at length 35. -/

namespace SunProfile
theorem net35 : Denominators g35 :=
  ofTiles (by decide +kernel) (by decide +kernel) arcs35
#print axioms net35
end SunProfile
