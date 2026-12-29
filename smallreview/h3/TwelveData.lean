/-!
# Arithmetic certificate primitives for length twelve

Scott Patterson with OpenAI Codex. The 12 entries of a grid are in increasing
position order. Empty menus designate the five fixed coefficients, encoded
in 18-bit fields. The high increments are measured in multiples of 126.
-/

namespace SunTwelve

def cap (i : Nat) : Nat := match min i (11-i) with
  | 0 => 39916800
  | 1 => 3628800
  | 2 => 725760
  | 3 => 241920
  | 4 => 120960
  | _ => 86400

def need (r i : Nat) : Nat :=
  (if (r+i)%8 = 0 then (cap i).gcd 256 else 1) *
  (if (r+i)%3 = 0 then (cap i).gcd 81 else 1) *
  (if (r+i)%5 = 0 then (cap i).gcd 25 else 1) *
  (cap i).gcd 77

def legal (r i c : Nat) : Bool :=
  decide (0 < c) && c % need r i == 0 && cap i % c == 0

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

def gridOK (r i : Nat) : List Slot → Bool
  | [] => true
  | u :: us =>
    u.choices.all (fun y => legal r i (u.m + 126*y)) && gridOK r (i+1) us

structure Slice where
  h : Nat
  bits : Nat

def required (pitch : Nat) : List Slice → Nat
  | [] => 0
  | c :: cs => (c.bits <<< (pitch*c.h)) ||| required pitch cs

structure Grid where
  r : Nat
  n : Nat
  slots : List Slot
  slices : List Slice

def Grid.pitch (g : Grid) : Nat := 11*g.n+1

def Grid.valid (g : Grid) : Bool :=
  let pitch := g.pitch
  let clip := (1 <<< (pitch*(g.n+1))) - 1
  let bits := required pitch g.slices
  decide (g.r < 120) && g.slots.length == 12 && gridOK g.r 0 g.slots &&
    g.slices.all (fun s => decide (s.h ≤ g.n) && s.bits >>> pitch == 0) &&
    bits &&& pack clip pitch g.slots == bits

end SunTwelve
