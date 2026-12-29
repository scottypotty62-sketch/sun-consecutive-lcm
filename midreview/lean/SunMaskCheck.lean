import SunMasks

/-!
# The two stored divisor tables

A balanced tree of divisibility tests has depth twelve. Each retained
positive divisor is recorded at its natural position or reflected.
-/

namespace SunPack

def tiles (F n : Nat) (place : Nat → Nat) : Nat → Nat → Nat
  | 0, x => if 0 < x ∧ x < n ∧ F%x=0 then 1 <<< (13*place x) else 0
  | e+1, x => tiles F n place e x ||| tiles F n place e (x+2^e)

def laneOnes (n : Nat) := ((1 <<< (13*n))-1)/8191

def maskCheck (p : Plan) : Bool :=
  decide (p.d.n ≤ 4096) &&
  p.d.forward == tiles p.d.F p.d.n id 12 0 &&
  p.d.reverse == tiles p.d.F p.d.n (fun x => p.d.n-x) 12 0 &&
  p.d.padding == 4095*laneOnes (2*p.d.n) &&
  p.mask == (laneOnes (p.U+1) ^^^ laneOnes p.L)

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem test23 : maskCheck plan23 = true := by decide +kernel
theorem test32 : maskCheck plan32 = true := by decide +kernel

#print axioms SunPack.test23
#print axioms SunPack.test32
end SunPack
