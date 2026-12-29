module
public import Sieve15BandData

namespace SunFifteen

@[expose] public def Verified (r s : Nat) (bands : List (Nat × Nat)) : Prop :=
  ∃ p : Packet, p.r = r ∧ p.s = s ∧ p.spans = bands ∧ p.ok = true

end SunFifteen
