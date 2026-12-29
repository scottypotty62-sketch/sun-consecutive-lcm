import TwelveData

/-!
# Explicit coefficient and residue-channel checks at length twelve

The profile of a grid supplies the baseline sum and first moment for given low
coefficients. Each marked high bit contributes 126 times its index to the
first moment. We enumerate z = 7 (a + 18 j). Multiplication by 7 permutes
the residue classes modulo 19,800,000. Dividing the transformed index by 18
leaves a channel a of 1,100,000 possible positions.
-/

namespace SunTwelve

structure Stats where
  ok : Bool
  s : Nat
  w : Nat

def put (i c : Nat) (ok : Bool) (tail : Stats) : Stats :=
  ⟨ok && tail.ok, c + tail.s, i*c + tail.w⟩

def profile (r i : Nat) : List Slot → Nat → Stats
  | [], _ => ⟨true, 0, 0⟩
  | u :: us, low =>
    if u.choices.isEmpty then
      let c := low%262144
      put i c (legal r i c) (profile r (i+1) us (low/262144))
    else
      put i u.m true (profile r (i+1) us low)

structure Source where
  g : Grid
  idx : Nat
  ok : g.valid = true
  bound : idx < g.slices.length

def Source.cell (v : Source) : Slice := v.g.slices[v.idx]'v.bound

structure Shift where
  src : Source
  low : Nat
  off : Nat

def Shift.valid (v : Shift) (a base : Nat) : Bool :=
  let g := v.src.g
  let f := profile g.r 0 g.slots v.low
  let s := f.s + 126*v.src.cell.h
  f.ok && decide (s ≤ 39916800) && 19800000 % (s*120) == 0 &&
    (7*(a + 18*(base+v.off))) % (s*120) == (s*g.r+f.w) % (s*120)

def stamps : List Shift → Nat
  | [] => 0
  | v :: vs => (v.src.cell.bits <<< v.off) ||| stamps vs

structure Region where
  base : Nat
  shifts : List Shift

def Region.valid (u : Region) (a : Nat) : Bool :=
  u.shifts.all (fun v => v.valid a u.base)

def channels : List Region → Nat
  | [] => 0
  | u :: us => (stamps u.shifts <<< u.base) ||| channels us

def check (a : Nat) (l : List Region) : Bool :=
  let bits := channels l
  let mask := (1 <<< 1100000) - 1
  l.all (fun u => u.valid a) && mask &&& (bits ||| (bits >>> 1100000)) == mask

end SunTwelve
