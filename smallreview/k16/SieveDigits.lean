module
public import SievePacket

/-!
# Arithmetic in independent twenty-bit fields

We use natural numbers throughout. The basic additive and multiplicative
lemmas require that every field through the one being read stays below
2^20. This condition prevents a carry from any lower-indexed field.
-/

@[expose] public section

namespace SunSixteen

def digit (x j : Nat) : Nat := (x >>> (20*j)) % 1048576

theorem digit_lt (x j : Nat) : digit x j < 1048576 :=
  Nat.mod_lt _ (by decide)

theorem digit_eq (x j : Nat) : digit x j = (x >>> (20*j)) % 2^20 := rfl

theorem digit_and (a b j : Nat) :
    digit (a &&& b) j = digit a j &&& digit b j := by
  rw [digit_eq,digit_eq,digit_eq,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem digit_xor (a b j : Nat) :
    digit (a ^^^ b) j = digit a j ^^^ digit b j := by
  rw [digit_eq,digit_eq,digit_eq,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem digit_full (a j : Nat) : digit a j &&& 1048575 = digit a j := by
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 20) (digit_lt a j)

theorem digit_first (x : Nat) : digit x 0 = x % 1048576 := by
  simp [digit]

theorem digit_succ (x j : Nat) : digit x (j+1) = digit (x / 1048576) j := by
  simp only [digit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.mul_succ, Nat.pow_add']

theorem digit_zero (i : Nat) : digit 0 i = 0 := by
  simp [digit, Nat.shiftRight_eq_div_pow]

theorem digit_add {x y n : Nat}
    (small : ∀ i < n, digit x i + digit y i < 1048576) :
    ∀ j < n, digit (x+y) j = digit x j + digit y j := by
  induction n generalizing x y with
  | zero => intro j hj; omega
  | succ n ih =>
    have z := small 0 (Nat.succ_pos _)
    rw [digit_first,digit_first] at z
    intro j hj
    cases j with
    | zero => rw [digit_first,digit_first,digit_first]; omega
    | succ j =>
      have dv : (x+y) / 1048576 = x/1048576 + y/1048576 := by omega
      rw [digit_succ,digit_succ,digit_succ,dv]
      exact ih (fun i hi => by
        rw [←digit_succ,←digit_succ]
        exact small _ (Nat.succ_lt_succ hi)) j (Nat.lt_of_succ_lt_succ hj)

theorem digit_mul {k x n : Nat}
    (small : ∀ i < n, k * digit x i < 1048576) :
    ∀ j < n, digit (k*x) j = k * digit x j := by
  induction k with
  | zero => intro j _; simp [digit_zero]
  | succ k ih =>
    have aux (i : Nat) (hi : i < n) : k * digit x i < 1048576 := by
      have a := small i hi
      rw [Nat.succ_mul] at a
      omega
    have eq := ih aux
    have ok (i : Nat) (hi : i < n) : digit (k*x) i + digit x i < 1048576 := by
      rw [eq i hi, ← Nat.succ_mul]
      exact small i hi
    intro j hj
    rw [Nat.succ_mul,Nat.succ_mul,digit_add ok j hj,eq j hj]

theorem pow_step (n : Nat) :
    (1 <<< ((n+1)*20) : Nat) = 1048576 * (1 <<< (n*20)) := by
  rw [Nat.succ_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
    Nat.pow_add']

theorem unit_pair (n : Nat) :
    1048575 * unitMask n + 1 = (1 <<< (n*20)) ∧
    unitMask (n+1) = 1 + 1048576 * unitMask n := by
  have step (m : Nat) (h : 1048575 * unitMask m + 1 = (1 <<< (m*20))) :
      unitMask (m+1) = 1 + 1048576 * unitMask m := by
    have e : (1 <<< ((m+1)*20) : Nat) - 1 = 1048575 * (1 + 1048576 * unitMask m) := by
      rw [pow_step]
      omega
    rw [unitMask,e,Nat.mul_div_cancel_left _ (by decide)]
  induction n with
  | zero => exact ⟨by decide,by decide⟩
  | succ n ih =>
    have eq : 1048575 * unitMask (n+1) + 1 = (1 <<< ((n+1)*20)) := by
      rw [ih.2,pow_step]
      omega
    exact ⟨eq,step _ eq⟩

theorem counter_pair (n : Nat) :
    1048575 * counter n + 1048576 * unitMask n = n * (1 <<< (n*20)) ∧
    counter (n+1) = 1048576 * (counter n + unitMask n) := by
  have step (m : Nat) (h : 1048575 * counter m + 1048576 * unitMask m =
      m * (1 <<< (m*20))) :
      1048575 * (1048576 * (counter m + unitMask m)) + 1048576 * unitMask (m+1) =
      (m+1) * (1 <<< ((m+1)*20)) := by
    have := (unit_pair m).1
    rw [(unit_pair m).2,pow_step,Nat.succ_mul m,
      Nat.mul_left_comm m 1048576]
    omega
  have recover (m : Nat) (h : 1048575 * counter m + 1048576 * unitMask m =
      m * (1 <<< (m*20))) : counter (m+1) = 1048576 * (counter m + unitMask m) := by
    have e : (m+1) * (1 <<< ((m+1)*20) : Nat) - 1048576 * unitMask (m+1) =
        1048575 * (1048576 * (counter m + unitMask m)) := by
      have := step _ h
      omega
    rw [counter,e,Nat.mul_div_cancel_left _ (by decide)]
  induction n with
  | zero => exact ⟨by decide,by decide⟩
  | succ n ih =>
    have eq : 1048575 * counter (n+1) + 1048576 * unitMask (n+1) =
        (n+1) * (1 <<< ((n+1)*20)) := by
      rw [ih.2]
      exact step _ ih.1
    exact ⟨eq,recover _ eq⟩

theorem digit_unit {n j : Nat} (h : j < n) : digit (unitMask n) j = 1 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [(unit_pair n).2]
    cases j with
    | zero => rw [digit_first]; omega
    | succ j =>
      rw [digit_succ,Nat.add_mul_div_left _ _ (by decide),show 1/1048576 = 0 by decide,
        Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ h)

theorem digit_const {k n j : Nat} (h : j < n) (hk : k < 1048576) :
    digit (k*unitMask n) j = k := by
  have ok (i : Nat) (hi : i < n) : k * digit (unitMask n) i < 1048576 := by
    rw [digit_unit hi,Nat.mul_one]
    exact hk
  rw [digit_mul ok j h,digit_unit h,Nat.mul_one]

theorem digit_counter {n : Nat} (hn : n ≤ 1048576) :
    ∀ j < n, digit (counter n) j = j := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    have eq := ih (by omega)
    have ok (i : Nat) (hi : i < n) :
        digit (counter n) i + digit (unitMask n) i < 1048576 := by
      rw [eq _ hi,digit_unit hi]
      omega
    intro j hj
    rw [(counter_pair n).2]
    cases j with
    | zero => rw [digit_first]; omega
    | succ j =>
      have h := Nat.lt_of_succ_lt_succ hj
      rw [digit_succ,Nat.mul_div_cancel_left _ (by decide),
        digit_add ok j h,eq _ h,digit_unit h]

theorem digit_sequence {s n j : Nat} (hn : s+n ≤ 1048576) (hj : j < n) :
    digit (counter n + s*unitMask n) j = j+s := by
  have sm : s < 1048576 := by omega
  have eq := digit_counter (show n ≤ 1048576 by omega)
  have ok (i : Nat) (hi : i < n) :
      digit (counter n) i + digit (s*unitMask n) i < 1048576 := by
    rw [eq _ hi,digit_const hi sm]
    omega
  rw [digit_add ok _ hj,eq _ hj,digit_const hj sm]

#print axioms SunSixteen.digit_sequence
end SunSixteen
