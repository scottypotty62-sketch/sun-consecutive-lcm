/-!
# Bit dilation and reversal

The natural number is a set of nonnegative indices, one bit per index.
Two binary networks are used in the arithmetic certificates. The first
sends a positive bit at y to f*y by moving the high half of each block.
The second exchanges the two halves at each level, reversing the bits.
All lemmas need soundness only. The masks may drop positive bits.
-/

namespace SunThirteen

def bands (width step : Nat) : Nat → Nat
  | 0 => (1 <<< width) - 1
  | k+1 =>
    let w := bands width step k
    w ||| (w <<< (step * (1 <<< k)))

def scatter (f : Nat) : Nat → Nat → Nat → Nat
  | 0, _, w => w
  | k+1, n, w =>
    let b := 1 <<< k
    scatter f k (n+1) ((w ||| (w <<< (b*(f-1)))) &&& bands b (b*f) (n+1))

def dilate (f depth w : Nat) : Nat :=
  if f = 1 then w else scatter f depth 0 (w &&& ((1 <<< (1 <<< depth))-1))

def reverseWord : Nat → Nat → Nat → Nat
  | 0, _, w => w
  | k+1, n, w =>
    let b := 1 <<< k
    let m := bands b (b+b) n
    let t := reverseWord k (n+1) w
    ((t &&& m) <<< b) ||| ((t >>> b) &&& m)

theorem band_low {width step k i : Nat} (h : (bands width step k).testBit i = true) :
    ∃ q r : Nat, r < width ∧ i = step*q+r := by
  induction k generalizing i with
  | zero =>
    rw [bands, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at h
    exact ⟨0, i, h, (Nat.zero_add _).symm⟩
  | succ k ih =>
    simp only [bands, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with b | ⟨l,b⟩
    · exact ih b
    · obtain ⟨q,r,lt,eq⟩ := ih b
      refine ⟨(1 <<< k)+q,r,lt,?_⟩
      rw [Nat.mul_add]
      omega

theorem split_unique {b q r s t : Nat} (hr : r < b) (ht : t < b)
    (e : b*q+r = b*s+t) : q = s ∧ r = t := by
  rcases Nat.lt_trichotomy q s with h | h | h
  · have a := Nat.mul_le_mul_left b (show q+1 ≤ s from h)
    rw [Nat.mul_succ] at a
    omega
  · subst q
    exact ⟨rfl, Nat.add_left_cancel e⟩
  · have a := Nat.mul_le_mul_left b (show s+1 ≤ q from h)
    rw [Nat.mul_succ] at a
    omega

theorem twice (x n : Nat) : (x+x)*n = x*(n+n) := by
  rw [Nat.add_mul, Nat.mul_add]

theorem shift_succ (k : Nat) :
    (1 <<< (k+1) : Nat) = (1 <<< k) + (1 <<< k) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
    Nat.pow_succ, Nat.mul_two]

def Spaced (b f source bits : Nat) : Prop :=
  ∀ j : Nat, bits.testBit j = true →
    ∃ q r : Nat, r < b ∧ j = (b*f)*q+r ∧ source.testBit (b*q+r) = true

theorem move {b f src w n : Nat} (hf : 2 ≤ f) (h : Spaced (b+b) f src w) :
    Spaced b f src ((w ||| (w <<< (b*(f-1)))) &&& bands b (b*f) n) := by
  intro j hj
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
  obtain ⟨k,u,hu,e⟩ := band_low hj.2
  have big : b+b ≤ b*f := by simpa only [Nat.mul_two] using Nat.mul_le_mul_left b hf
  have hu' : u < b*f := by omega
  rcases hj.1 with a | ⟨l,a⟩
  · obtain ⟨q,r,hr,eq,bit⟩ := h j a
    rw [Nat.add_mul, twice] at eq
    have ur := (split_unique hu' (Nat.lt_of_lt_of_le hr big) (e.symm.trans eq)).2
    refine ⟨q+q,r,by omega,eq,?_⟩
    rwa [twice] at bit
  · obtain ⟨q,r,hr,eq,bit⟩ := h _ a
    rw [Nat.add_mul, twice] at eq
    have val : b*(f-1) = b*f-b := by rw [Nat.mul_sub, Nat.mul_one]
    have ge : b ≤ r := by
      apply Nat.le_of_not_gt
      intro low
      have z : b*(f-1)+r < b*f := by omega
      have ueq : u = b*(f-1)+r :=
        (split_unique (q := k) (s := q+q) hu' z (by omega)).2
      omega
    refine ⟨q+q+1,r-b,by omega,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [twice] at bit
      rw [Nat.mul_succ, show b*(q+q)+b+(r-b) = b*(q+q)+r by omega]
      exact bit

theorem scatter_ok {k f n src w : Nat} (hf : 2 ≤ f)
    (h : Spaced (1 <<< k) f src w) : Spaced 1 f src (scatter f k n w) := by
  induction k generalizing w n with
  | zero => exact h
  | succ k ih =>
    rw [shift_succ] at h
    exact ih (move hf h)

theorem dilate_ok {f k w j : Nat} (hf : 0 < f) (h : (dilate f k w).testBit j = true) :
    ∃ y : Nat, w.testBit y = true ∧ j = f*y := by
  by_cases one : f = 1
  · exact ⟨j, by simpa only [dilate, one, if_true] using h, by rw [one,Nat.one_mul]⟩
  have start : Spaced (1 <<< k) f w (w &&& ((1 <<< (1 <<< k))-1)) := by
    intro i hi
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.shiftLeft_eq 1 (1 <<< k),
       Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
    exact ⟨0,i,hi.2,(Nat.zero_add _).symm, by simpa using hi.1⟩
  simp only [dilate, if_neg one] at h
  obtain ⟨q,r,hr,e,bit⟩ := scatter_ok (show 2 ≤ f by omega) start j h
  have er : r = 0 := by omega
  exact ⟨q, by simpa [er] using bit, by simpa [er] using e⟩

def Flipped (b src w : Nat) : Prop :=
  ∀ j : Nat, w.testBit j = true →
    ∃ q r : Nat, r < b ∧ j = b*q+r ∧ src.testBit (b*q+(b-1-r)) = true

theorem Flipped.get {b src w q r : Nat} (h : Flipped b src w)
    (hr : r < b) (bit : w.testBit (b*q+r) = true) :
    src.testBit (b*q+(b-1-r)) = true := by
  obtain ⟨t,u,hu,e,hb⟩ := h _ bit
  obtain ⟨rfl,rfl⟩ := split_unique hr hu e
  exact hb

theorem exchange {b src w n : Nat} (h : Flipped b src w) :
    Flipped (b+b) src (((w &&& bands b (b+b) n) <<< b) |||
      ((w >>> b) &&& bands b (b+b) n)) := by
  intro j hj
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
  rcases hj with ⟨le, bit, e⟩ | ⟨bit,e⟩
  · obtain ⟨q,r,hr,eq⟩ := band_low e
    refine ⟨q,b+r,by omega,by omega,?_⟩
    rw [eq, twice] at bit
    rw [twice, show b+b-1-(b+r) = b-1-r by omega]
    exact h.get hr bit
  · obtain ⟨q,r,hr,eq⟩ := band_low e
    refine ⟨q,r,by omega,eq,?_⟩
    have a : b+j = b*(q+q+1)+r := by rw [eq, twice, Nat.mul_succ]; omega
    rw [a] at bit
    have t := h.get hr bit
    rw [Nat.mul_succ] at t
    rw [twice, show b*(q+q)+(b+b-1-r) = b*(q+q)+b+(b-1-r) by omega]
    exact t

theorem flipped (k n w : Nat) : Flipped (1 <<< k) w (reverseWord k n w) := by
  induction k generalizing n with
  | zero =>
    intro j hj
    exact ⟨j,0,by decide,by simp,by simpa [reverseWord] using hj⟩
  | succ k ih =>
    rw [shift_succ]
    exact exchange (ih (n+1))

theorem reverse_ok {i k n w : Nat} (hi : i < (1 <<< k : Nat))
    (h : (reverseWord k n w).testBit i = true) :
    w.testBit ((1 <<< k) - 1 - i) = true := by
  simpa using (flipped k n w).get (q := 0) hi (by simpa using h)

#print axioms SunThirteen.dilate_ok
#print axioms SunThirteen.reverse_ok
end SunThirteen
