import SunCensus
import SunRank

/-!
# Integer folds for the schedule certificates

The finite evaluator works only with natural numbers. These statements
supply the link to finset LCM, to the common modulus and to the
product of prime powers governing the rank test.
-/
namespace SunTail
open Finset

def multiple : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (multiple n)

theorem multiple_eq (n : ℕ) : multiple n = (Icc 1 n).lcm id := by
  induction n with
  | zero => simp [multiple]
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [multiple,ih,e,Finset.lcm_insert]
    rfl

theorem multiple_div {i n : ℕ} (h : 0 < i) (hi : i ≤ n) : i ∣ multiple n := by
  rw [multiple_eq]
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h,hi⟩)

def modulus (k : ℕ) := Nat.gcd (k-1).factorial (k.factorial / multiple (k/2))

theorem modulus_eq (k : ℕ) : modulus k = SunExact.G k := by
  rw [modulus,multiple_eq]
  rfl

def tax (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => tax k n * ((n+1) / Nat.gcd (n+1) k)

theorem tax_eq (k n : ℕ) : tax k n = ∏ d ∈ Icc 1 n, d / d.gcd k := by
  induction n with
  | zero => simp [tax]
  | succ n ih => rw [prod_Icc_succ_top (by omega : 1 ≤ n+1),tax,ih]

theorem tax_ne (k n : ℕ) : tax k n ≠ 0 := by
  rw [tax_eq]
  apply prod_ne_zero_iff.mpr
  intro d hd
  have pos : 0 < d := (mem_Icc.mp hd).1
  exact (Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pos)).ne'

theorem tax_bound {k : ℕ} (hk : 0 < k) (L : ℕ) :
    SunRank.E k L ≤ tax k (L-1) := by
  have ht := Nat.pos_of_ne_zero (tax_ne k (L-1))
  apply Nat.le_of_dvd ht
  apply dvd_trans _ (SunStart.partial_prod k.primesBelow ht)
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  apply pow_dvd_pow
  rw [tax_eq]
  have nn (d : ℕ) (hd : d ∈ Icc 1 (L-1)) : d / d.gcd k ≠ 0 := by
    have pos : 0 < d := (mem_Icc.mp hd).1
    exact (Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pos)).ne'
  rw [Nat.factorization_prod_apply nn,← SunRank.strip (Nat.prime_of_mem_primesBelow hp)]
  apply sum_le_sum
  intro i hi
  have pos : 0 < i := (mem_Icc.mp hi).1
  rw [Nat.factorization_div (Nat.gcd_dvd_left i k),Finsupp.tsub_apply,
    Nat.factorization_gcd pos.ne' hk.ne',Finsupp.inf_apply]
  omega

theorem charge_le {k l w u : ℕ} (w2 : 2^w ∣ (k-1).factorial)
    (up : (k-1).factorial < (u+1)*(u+1)) :
    SunLong.charge k l + k.primeCounting' * Nat.sqrt (k-1).factorial ≤
      max ((SunLong.index k l).factorial * (k-1-SunLong.index k l).factorial)
        ((k-1).factorial / 2^w) + census k * u := by
  have v := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp w2
  exact Nat.add_le_add (max_le_max le_rfl (Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) v) (by positivity)))
    (Nat.mul_le_mul (census_ok k) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr up)))

end SunTail
#print axioms SunTail.modulus_eq
#print axioms SunTail.tax_bound
#print axioms SunTail.charge_le
