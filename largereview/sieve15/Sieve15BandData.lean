module
public import SievePacket

@[expose] public section

/-!
# Row checks for length fifteen

Each panel selects remainders and a common set of quotient translations.
The first group certifies all selected remainders at every translation
in that panel. The second group covers all target quotients when combined
with its translations. No intersection or uniqueness assumption is needed.
-/
namespace SunFifteen
open SunSixteen (Site Group)

def cap (i : Nat) : Nat :=
  match min i (14-i) with
  | 0 => 87178291200
  | 1 => 6227020800
  | 2 => 958003200
  | 3 => 239500800
  | 4 => 87091200
  | 5 => 43545600
  | 6 => 29030400
  | _ => 25401600

def need (r i : Nat) : Nat :=
  (if (r+i)%8 = 0 then (cap i).gcd 2048 else 1) *
  (if (r+i)%3 = 0 then (cap i).gcd 243 else 1) *
  (if (r+i)%5 = 0 then (cap i).gcd 25 else 1) *
  (if (r+i)%7 = 0 then (cap i).gcd 49 else 1) *
  (cap i).gcd 11 * (cap i).gcd 13

def legal (r i c : Nat) : Bool :=
  decide (0 < c) && c % need r i == 0 && cap i % c == 0

def baseline (r i : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => legal r i c && baseline r (i+1) cs

def sums (i : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | c :: cs =>
    let p := sums (i+1) cs
    (c+p.1,c*i+p.2)

def distinct : List Nat → Bool
  | [] => true
  | i :: is => !(is.contains i) && distinct is

def menus (r step : Nat) (base : List Nat) (p : Site) : Bool :=
  decide (p.i < 15) &&
    p.xs.all (fun x => legal r p.i (base.getD p.i 0 + step*x))

abbrev Panel := Nat × List Nat

def masks : List Panel → Nat
  | [] => 0
  | p :: ps => p.1 ||| masks ps

def moved (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => (w <<< a) ||| moved w xs

def panelsOK (q L H goal : Nat) (ps : List Panel) : Bool :=
  let all := (1 <<< q) - 1
  (all &&& masks ps == all) &&
    ps.all (fun p =>
      (goal &&& moved H p.2 == goal) &&
       p.2.all (fun j => p.1 &&& (L >>> (q*j)) == p.1))

def window (w q goal : Nat) (b : Nat × Nat) : Bool :=
  let lo := (b.1-w)/q
  let hi := (b.2-w)/q
  let c := ((1 <<< (hi-lo))-1 : Nat) <<< lo
  w + q*lo == b.1 && w + q*hi == b.2 && c &&& goal == c

structure Packet where
  r : Nat
  s : Nat
  q : Nat
  base : List Nat
  low : Group
  high : Group
  goal : Nat
  panels : List Panel
  spans : List (Nat × Nat)

def Packet.ok (p : Packet) : Bool :=
  let m := sums 0 p.base
  (decide (p.r < 840) && decide (0 < p.q) && decide (p.s ≤ 87178291200) &&
    25401600000 % (p.s*840) == 0) &&
  (p.base.length == 15 && baseline p.r 0 p.base) &&
  (p.low.sites.all (menus p.r 1 p.base) && p.high.sites.all (menus p.r p.q p.base) &&
    distinct (p.low.sites.map Site.i ++ p.high.sites.map Site.i)) &&
  (m.1 + p.low.t + p.q * p.high.t == p.s) &&
  (p.low.ok && p.high.ok) &&
  panelsOK p.q p.low.out p.high.out p.goal p.panels &&
  p.spans.all (window m.2 p.q p.goal)

end SunFifteen
