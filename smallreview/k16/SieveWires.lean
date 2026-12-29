module
public import SieveDigits

/-!
# Moving an indexed bit to a field

The selector circuit shifts the upper half of each current block.
Only the chosen offsets need a completeness argument. Selector inputs
at other offsets may choose either branch of the menu search.
-/

@[expose] public section

namespace SunSixteen

theorem two_halves (k : Nat) :
    (1 <<< (k+1) : Nat) = (1 <<< k) + (1 <<< k) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,Nat.pow_succ,Nat.mul_two]

theorem band_bit {b s k q r : Nat} (hq : q < 1 <<< k) (hr : r < b) :
    (bands b s k).testBit (s*q+r) = true := by
  induction k generalizing q with
  | zero =>
    have e : q = 0 := by change q < 1 at hq; omega
    rw [bands,e,Nat.mul_zero,Nat.zero_add,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hr
  | succ k ih =>
    rw [two_halves] at hq
    rw [bands,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : q < (1 <<< k : Nat)
    · exact Or.inl (ih h)
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      have e : s*q = s*(1 <<< k) + s*(q-(1 <<< k)) := by
        rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_not_gt h)]
      rw [e,Nat.add_assoc,Nat.add_sub_cancel_left]
      exact ⟨Nat.le_add_right _ _,ih (by omega)⟩

theorem wire_bit {d k q r w : Nat} (hk : k ≤ d)
    (hq : q < (1 <<< (d-k) : Nat)) (hr : r < (1 <<< k : Nat))
    (hw : w.testBit ((20*(1 <<< k))*q+r) = true) :
    (wires d k w).testBit (20*((1 <<< k)*q+r)) = true := by
  induction k generalizing w q r with
  | zero =>
    change r < 1 at hr
    have e : r = 0 := by omega
    simpa [wires,e] using hw
  | succ k ih =>
    let b : Nat := 1 <<< k
    have upp : q+q+1 < (1 <<< (d-k) : Nat) := by
      rw [show d-k = d-(k+1)+1 by omega,two_halves]
      omega
    rw [two_halves] at hr hw
    change r < b+b at hr
    change w.testBit (20*(b+b)*q+r) = true at hw
    rw [show 20*(b+b)*q+r = (20*b)*(q+q)+r by rw [Nat.mul_add,Nat.add_mul,Nat.mul_add]] at hw
    rw [wires,two_halves]
    change (wires d k ((w ||| (w <<< (19*b))) &&& bands b (20*b) (d-k))).testBit
      (20*((b+b)*q+r)) = true
    rw [show (b+b)*q = b*(q+q) by rw [Nat.add_mul,Nat.mul_add]]
    by_cases h : r < b
    · have low : q+q < (1 <<< (d-k) : Nat) := by omega
      apply ih (by omega) low h
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
      exact ⟨Or.inl hw,band_bit low h⟩
    · have high : r-b < b := by omega
      rw [show b*(q+q)+r = b*(q+q+1)+(r-b) by rw [Nat.mul_succ]; omega]
      apply ih (by omega) upp high
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
      refine ⟨Or.inr ?_,band_bit upp high⟩
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.mul_succ]
      refine ⟨by omega,?_⟩
      rw [show 20*b*(q+q)+20*b+(r-b)-19*b = 20*b*(q+q)+r by omega]
      exact hw

theorem first_wire {j d w : Nat} (hj : j < 1 <<< d) (h : w.testBit j = true) :
    (wires d d w).testBit (20*j) = true := by
  have high : 0 < (1 <<< (d-d) : Nat) := by simp
  simpa using wire_bit (w := w) (Nat.le_refl d) high hj (by simpa using h)

theorem first_bit (x j : Nat) :
    (x.testBit (20*j) = true) ↔ digit x j % 2 = 1 := by
  have e := Nat.testBit_mod_two_pow (x >>> (20*j)) 20 0
  rw [Nat.testBit_shiftRight,Nat.add_zero,Nat.testBit_zero] at e
  rw [digit_eq]
  have z : decide (0 < 20 : Prop) = true := by decide
  rw [z,Bool.true_and] at e
  rw [←e,decide_eq_true_eq]

theorem digit_spread {n j : Nat} (d w : Nat) (h : j < n) :
    digit (spread d (unitMask n) w) j = 1048575 * (digit (wires d d w) j % 2) := by
  have eq (i : Nat) (hi : i < n) :
      digit (wires d d w &&& unitMask n) i = digit (wires d d w) i % 2 := by
    rw [digit_and,digit_unit hi,Nat.and_one_is_mod]
  have small (i : Nat) (hi : i < n) :
      1048575 * digit (wires d d w &&& unitMask n) i < 1048576 := by
    rw [eq i hi]
    omega
  rw [spread,Nat.mul_comm,digit_mul small j h,eq _ h]

theorem digit_spread_cases {n j : Nat} (d w : Nat) (h : j < n) :
    digit (spread d (unitMask n) w) j = 0 ∨
    digit (spread d (unitMask n) w) j = 1048575 := by
  rw [digit_spread d w h]
  omega

theorem digit_wanted {n d w j : Nat} (hn : n ≤ (1 <<< d : Nat))
    (hj : j < n) (bit : w.testBit j = true) :
    digit (spread d (unitMask n) w) j = 1048575 := by
  rw [digit_spread d w hj,
    (first_bit _ _).mp (first_wire (Nat.lt_of_lt_of_le hj hn) bit),Nat.mul_one]

#print axioms SunSixteen.digit_wanted
end SunSixteen
