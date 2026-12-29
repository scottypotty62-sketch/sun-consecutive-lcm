module
public import SieveBandData

namespace SunSixteen

@[expose] public def Verified (r s : Nat) (bands : List (Nat × Nat)) : Prop :=
  ∃ p : Packet, p.r = r ∧ p.s = s ∧ p.spans = bands ∧ p.ok = true

end SunSixteen
