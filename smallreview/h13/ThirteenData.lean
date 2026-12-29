/-!
# Length thirteen, mixed starting periods

Scott Patterson with OpenAI Codex. A grid holds all thirteen sites in
increasing order. Each nonempty high menu lists normalized increments to
the coefficient at one site. Every allowed coefficient is separately
checked against the guard for this grid's starting modulus and residue.
-/

namespace SunThirteen

def cap (i : Nat) : Nat := match min i (12-i) with
  | 0 => 479001600
  | 1 => 39916800
  | 2 => 7257600
  | 3 => 2177280
  | 4 => 967680
  | 5 => 604800
  | _ => 518400

def need (p r i : Nat) : Nat :=
  (if (r+i)%p.gcd 8 = 0 then (cap i).gcd 1024 else 1) *
  (if (r+i)%p.gcd 9 = 0 then (cap i).gcd 243 else 1) *
  (if (r+i)%p.gcd 5 = 0 then (cap i).gcd 25 else 1) *
  (if (r+i)%p.gcd 7 = 0 then (cap i).gcd 7 else 1) *
  (if (r+i)%p.gcd 11 = 0 then (cap i).gcd 11 else 1)

def legal (p r i c : Nat) : Bool :=
  decide (0 < c) && c % need p r i == 0 && cap i % c == 0

structure Slot where
  m : Nat
  choices : List Nat

def spread (scale bits : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (bits <<< (y * scale)) ||| spread scale bits ys

def pack (clip stride : Nat) : List Slot → Nat
  | [] => 1
  | u :: us =>
    let tail := pack clip (stride+1) us
    if u.choices.isEmpty then tail else clip &&& spread stride tail u.choices

def gridOK (p r scale i : Nat) : List Slot → Bool
  | [] => true
  | u :: us =>
    u.choices.all (fun y => legal p r i (u.m + scale*y)) && gridOK p r scale (i+1) us

structure Slice where
  h : Nat
  bits : Nat

def required (pitch : Nat) : List Slice → Nat
  | [] => 0
  | c :: cs => (c.bits <<< (pitch*c.h)) ||| required pitch cs

structure Grid where
  p : Nat
  r : Nat
  f : Nat
  n : Nat
  slots : List Slot
  slices : List Slice

def Grid.pitch (g : Grid) : Nat := 12*g.n+1

def Grid.scale (g : Grid) : Nat := 126*g.f

def Grid.valid (g : Grid) : Bool :=
  let pitch := g.pitch
  let clip := (1 <<< (pitch*(g.n+1))) - 1
  let bits := required pitch g.slices
  decide (g.r < g.p) && decide (0 < g.f) && g.slots.length == 13 &&
    gridOK g.p g.r g.scale 0 g.slots &&
    g.slices.all (fun s => decide (s.h ≤ g.n) && s.bits >>> pitch == 0) &&
    bits &&& pack clip pitch g.slots == bits

end SunThirteen
