/-!
# Integer certificates for many binary scales at once

A signal p stores one positive relative denominator at each binary
exponent. The angular coordinate of a target z at level j is
2^(p.H-j) * z. The same normalized divisor can serve several levels.

The natural certificate is a binary tree. Zero closes a gap. The second
low bit distinguishes a split by exponent from adding one divisor. The
next sixteen bits give the length of the left child's code. A divisor
node uses a+2 more bits for its value at the bottom level a.
-/

namespace SunProfile

structure Grid where
  F : Nat
  H : Nat
  width : Nat
  bottom : Nat
  top : Nat
  levels : Nat

def ratio (p : Grid) (j : Nat) : Nat := ((p.levels >>> (24*j)) &&& 16777215)+1

def worst (p : Grid) (a : Nat) : Nat → Nat
  | 0 => ratio p a
  | r+1 => max (worst p a r) (ratio p (a+r+1))

def gap (x y L U R : Nat) : Bool :=
  if y=0 then decide (R*U ≤ (R+1)*x)
  else decide (y ≤ L) || decide (R*y ≤ (R+1)*x)

def len (code : Nat) := (code >>> 2) &&& 65535

def point (code a : Nat) := (code >>> 18) &&& ((1 <<< (a+2))-1)

def lhs (code start : Nat) := (code >>> start) &&& ((1 <<< len code)-1)

def rhs (code start : Nat) := code >>> (start + len code)

def check (p : Grid) (L U : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a,b,x,y,_ => gap x y L U (worst p a (b-a))
  | n+1, a,b,x,y,code =>
    if code=0 then gap x y L U (worst p a (b-a))
    else if (code &&& 2)=0 then
      let mid := (a+b)/2
      decide (a<b) &&
        check p L U n a mid x y (lhs code 18) &&
        check p L U n (mid+1) b x y (rhs code 18)
    else
      let d := point code a
      let u := d <<< (p.H-a)
      decide (0<d) && p.F%(d <<< (b-a)) == 0 &&
        check p L U n a b x u (lhs code (20+a)) &&
        check p L U n a b u y (rhs code (20+a))

def unit (p : Grid) : Nat := 1 <<< (p.H-p.width)

def tile (p : Grid) (i code : Nat) : Bool :=
  check p (i*unit p) ((i+1)*unit p) 48 p.bottom p.top 0 0 code

end SunProfile
