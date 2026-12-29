module

@[expose] public section

/-!
# Parallel verification of coefficient choices

For one prescribed total t and every requested moment y, choose one
entry from each site's menu. A column of the selector table encodes
one bit of the chosen index for all y at once. Spatially separate the
bits into twenty-bit fields, use them to choose legal increments, and
then test both sums independently in each requested field.

None of the menu entries, column values or Boolean evaluations are
assumed correct. The proof reads these as natural numbers. Field bounds
ensure that no carries contaminate neighbouring fields.
-/
namespace SunSixteen

def unitMask (n : Nat) : Nat := ((1 <<< (n*20)) - 1) / 1048575
def counter (n : Nat) : Nat := (n * (1 <<< (n*20)) - 1048576 * unitMask n) / 1048575

def bands (width step : Nat) : Nat → Nat
  | 0 => (1 <<< width) - 1
  | k+1 =>
    let w := bands width step k
    w ||| (w <<< (step * (1 <<< k)))

def wires (d : Nat) : Nat → Nat → Nat
  | 0, w => w
  | k+1, w =>
    let b := 1 <<< k
    let m := bands b (20*b) (d-k)
    wires d k ((w ||| (w <<< (19*b))) &&& m)

def spread (d u w : Nat) : Nat := (wires d d w &&& u) * 1048575

def mux (u : Nat) : List Nat → List Nat → Nat × List Nat
  | [], [] => (0,[])
  | [], x::xs => (x*u,xs)
  | c::cs, xs =>
    let a := mux u cs xs
    let b := mux u cs a.2
    (a.1 ^^^ ((a.1 ^^^ b.1) &&& c),b.2)

structure Site where
  i : Nat
  xs : List Nat
  cols : List Nat

def total (d u : Nat) : List Site → Nat × Nat
  | [] => (0,0)
  | s :: ss =>
    let a := (mux u (s.cols.map (spread d u)) s.xs).1
    let b := total d u ss
    (a+b.1,s.i*a+b.2)

structure Group where
  t : Nat
  start : Nat
  n : Nat
  d : Nat
  want : Nat
  sites : List Site

def Group.out (g : Group) : Nat := g.want <<< g.start

def Group.ok (g : Group) : Bool :=
  let u := unitMask g.n
  let pair := total g.d u g.sites
  let m := spread g.d u g.want
  decide (g.t < 4096) && decide (g.start + g.n ≤ 1048576) &&
    decide (g.n ≤ (1 <<< g.d)) && decide (g.want < (1 <<< g.n)) &&
    decide (g.sites.length ≤ 16) &&
    g.sites.all (fun s => decide (s.i < 16) && s.xs.all (fun x => decide (x < 4096))) &&
    ((pair.1 &&& m) == ((g.t*u) &&& m)) &&
    ((pair.2 &&& m) == ((counter g.n + g.start*u) &&& m))

end SunSixteen
