import ThirteenData
import ThirteenWire

/-!
# Low coefficients and periodic masks for length thirteen

Channel a indexes v = a + 18*j, representing z = 7*v modulo 81,259,200.
Each shift is checked against the smaller period of its own progression.
Copies spaced by that period may be combined before reflection. The low
coefficients occupy 24-bit fields in increasing order of site index.
-/

namespace SunThirteen

structure Stats where
  ok : Bool
  s : Nat
  w : Nat

def put (i c : Nat) (ok : Bool) (tail : Stats) : Stats :=
  ⟨ok && tail.ok, c + tail.s, i*c + tail.w⟩

def profile (p r i : Nat) : List Slot → Nat → Stats
  | [], _ => ⟨true,0,0⟩
  | u :: us, low =>
    if u.choices.isEmpty then
      let c := low%16777216
      put i c (legal p r i c) (profile p r (i+1) us (low/16777216))
    else
      put i u.m true (profile p r (i+1) us low)

structure Ref where
  g : Grid
  idx : Nat
  ok : g.valid = true
  bound : idx < g.slices.length

def Ref.cell (v : Ref) : Slice := v.g.slices[v.idx]'v.bound

structure Source where
  ref : Ref
  bits : Nat
  depth : Nat
  ok : bits &&& dilate ref.g.f depth ref.cell.bits = bits

def direct (u : Ref) (e : u.g.f = 1) : Source :=
  ⟨u, u.cell.bits, 0, by simp only [dilate, e, if_true, Nat.and_self]⟩

structure Shift where
  src : Source
  low : Nat
  off : Nat

def Shift.valid (v : Shift) (a step base : Nat) : Bool :=
  let g := v.src.ref.g
  let f := profile g.p g.r 0 g.slots v.low
  let s := f.s + g.scale*v.src.ref.cell.h
  f.ok && decide (s ≤ 479001600) && s*g.p == 18*step && 81259200 % (s*g.p) == 0 &&
    (7*(a + 18*(base+v.off))) % (s*g.p) == (s*g.r+f.w) % (s*g.p)

def stamps : List Shift → Nat
  | [] => 0
  | v :: vs => (v.src.bits <<< v.off) ||| stamps vs

structure Region where
  base : Nat
  shifts : List Shift

def Region.valid (u : Region) (a step : Nat) : Bool :=
  u.shifts.all (fun v => v.valid a step u.base)

def layers : List Region → Nat
  | [] => 0
  | u :: us => (stamps u.shifts <<< u.base) ||| layers us

def tile (step bits : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => bits ||| (tile step bits k <<< step)

structure Batch where
  step : Nat
  copies : Nat
  regions : List Region

def Batch.word (b : Batch) : Nat :=
  let v := layers b.regions
  let w := ((1 <<< b.step)-1) &&& (v ||| (v >>> b.step))
  tile b.step w b.copies

def channel : List Batch → Nat
  | [] => 0
  | b :: bs => b.word ||| channel bs

def valid (a : Nat) (l : List Batch) : Bool :=
  l.all (fun b => b.regions.all (fun u => u.valid a b.step))

def opposite (a : Nat) := (18-a)%18

def mirrored (a w : Nat) : Nat :=
  let down := (reverseWord 23 0 w) >>> (8388608 - 4514400)
  if a = 0 then down <<< 1 else down

def check (a : Nat) (l z : List Batch) : Bool :=
  let mask := (1 <<< 4514400) - 1
  mask &&& (channel l ||| mirrored a (channel z)) == mask

end SunThirteen
