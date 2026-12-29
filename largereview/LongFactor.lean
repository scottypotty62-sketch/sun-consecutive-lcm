import LongCore
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Factorial estimates for the single-region schedule

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Opposite factors give a useful upper bound on the factorial. Two layers
of even factors suffice for the entire correction list at every site.
-/

namespace SunLong
open Finset

set_option maxHeartbeats 650000
set_option maxRecDepth 5000
variable {k l : ℕ}

theorem even_factorial (n : ℕ) : 2^n * n.factorial ∣ (2*n).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := ih.trans (Nat.factorial_dvd_factorial (Nat.le_succ _))
    rw [pow_succ,Nat.factorial_succ,
      show 2^n*2*((n+1)*n.factorial) = (2*n+2)*(2^n*n.factorial) by ring,
      Nat.mul_succ, Nat.factorial_succ (2*n+1)]
    exact Nat.mul_dvd_mul_left _ a

theorem two_layers (w : ℕ) :
    2^(w+w/2)*(w/2).factorial ∣ (2*w).factorial := by
  have h := (even_factorial (w/2)).trans
    (Nat.factorial_dvd_factorial (by omega : 2*(w/2) ≤ w))
  rw [pow_add,Nat.mul_assoc]
  exact (Nat.mul_dvd_mul_left _ h).trans (even_factorial w)

theorem Scale.digit (h : Scale k l) {j a : ℕ} (hj : j ≤ nd k l)
    (ha : 0 < a) (ha' : a < 2*radix l) : a*(radix l)^j ∣ common k := by
  let w := (k-1)/4
  have ar := h.radix_size.2.1
  have one : a ∣ (w/2).factorial := Nat.dvd_factorial ha (by unfold w; omega)
  have up : radix l ^ j ∣ 2^(w+w/2) := by
    unfold radix
    rw [← pow_mul]
    exact pow_dvd_pow _ ((Nat.mul_le_mul_left _ hj).trans h.count.2.2)
  rw [Nat.mul_comm]
  exact (Nat.mul_dvd_mul up one).trans ((two_layers w).trans
    (Nat.factorial_dvd_factorial (by unfold w; omega : 2*w ≤ (k-1)/2)))

theorem factorial_tail (n m x : ℕ) (h : x ≤ n+1) : x^m ≤ (n+m).factorial := by
  induction m with
  | zero => rw [Nat.add_zero,pow_zero]; exact Nat.factorial_pos n
  | succ m ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem Scale.mass_low (h : Scale k l) : 2^(4*k) ≤ (k-1).factorial := by
  have a := h.hk
  let n := k-1-k/2
  calc
    _ ≤ 2^(10*(k/2)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^10)^(k/2) := pow_mul _ _ _
    _ ≤ (n+k/2).factorial := factorial_tail _ _ _ (by unfold n; omega)
    _ = _ := by rw [show n+k/2=k-1 by unfold n; omega]

theorem square_pair (i j x : ℕ) (h : i+j ≤ 2*x) : i*j ≤ x*x := by
  have t := Nat.pow_le_pow_left h 2
  have ord (a b : ℕ) (ab : a ≤ b) : 4*(a*b) ≤ (a+b)^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
    rw [show (a+(a+d))^2 = 4*(a*(a+d))+d^2 by ring]
    exact Nat.le_add_right .. 
  have h₁ : 4*(i*j) ≤ (i+j)^2 := by
    rcases le_total i j with e|e
    · exact ord _ _ e
    · rw [Nat.mul_comm i j, Nat.add_comm]
      exact ord _ _ e
  rw [show (2*x)^2 = 4*(x*x) by ring] at t
  exact Nat.le_of_mul_le_mul_left (h₁.trans t) (by decide)

theorem Scale.mass_high (h : Scale k l) : (k-1).factorial ≤ 2^(l*(k-1)) := by
  have hi := h.hi
  rw [pow_succ] at hi
  let n := k-1
  let f := fun i : ℕ => i+1
  have r : (∏ i ∈ range n, f i) = n.factorial :=
    (Nat.factorial_eq_prod_range_add_one _).symm
  have s : (∏ i ∈ range n, f (n-1-i)) = n.factorial :=
    (prod_range_reflect f n).trans r
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  change n.factorial^2 ≤ (2^(l*n))^2
  rw [pow_two,← r]
  conv_lhs => rhs; rw [r, ← s]
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ range n, (2^l)*(2^l) := by
      apply prod_le_prod'
      intro i hi'
      have t := mem_range.mp hi'
      apply square_pair
      unfold f
      unfold n at *
      omega
    _ = _ := by rw [prod_const,card_range,mul_pow, ← pow_mul,pow_two]

theorem four_choose (d n : ℕ) (h : 4*d ≤ n) : 4^d ≤ n.choose d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [← Nat.add_one_mul_choose_eq, pow_succ,
          show 4^d*4*(d+1) = (4*(d+1))*4^d by ring]
      exact Nat.mul_le_mul h (ih n (by omega))

theorem choose_toward {d n e : ℕ} (a : d ≤ e) (b : e ≤ n/2) :
    n.choose d ≤ n.choose e := by
  induction e, a using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

def charge (k l : ℕ) :=
  let M := (k-1).factorial
  let j := index k l
  max (j.factorial*(k-1-j).factorial) (M/2^(M.factorization 2))

theorem Scale.charge_bound (h : Scale k l) : charge k l * 2^costExponent k ≤ (k-1).factorial := by
  let d := (k-1)/4
  let M := (k-1).factorial
  let j := index k l
  obtain ⟨left,right⟩ := h.index_bounds
  have hc : 2^costExponent k ≤ (k-1).choose j := by
    change 2^(2*d) ≤ _
    rw [pow_mul]
    exact (four_choose d (k-1) (by unfold d; omega)).trans (choose_toward left right)
  have f : 2^costExponent k ∣ M := by
    have b := even_factorial (costExponent k)
    exact (Nat.dvd_mul_right ..).trans (b.trans (Nat.factorial_dvd_factorial
      (by unfold costExponent; omega : 2*costExponent k ≤ k-1)))
  have r : costExponent k ≤ M.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp f
  change max (j.factorial*(k-1-j).factorial) (M/2^(M.factorization 2))*2^costExponent k ≤ M
  rw [Nat.mul_comm]
  rcases le_total (M/2^(M.factorization 2)) (j.factorial*(k-1-j).factorial) with t|t
  · rw [max_eq_left t]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← Nat.mul_assoc,Nat.choose_mul_factorial_mul_factorial
      (show j ≤ k-1 by unfold j; omega)]
  · rw [max_eq_right t]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) r)).trans ?_
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

#print axioms SunLong.Scale.digit
#print axioms SunLong.Scale.mass_high
#print axioms SunLong.Scale.charge_bound
end SunLong
