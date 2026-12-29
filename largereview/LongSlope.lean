import LongFactor
import SunTower
import Mathlib.Data.Nat.Sqrt

/-!
# Initial slope and termination budget

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Use one multiple of 31! strictly above the required amount. This
clears every possible multiplier and the dyadic auxiliary denominator.
-/

namespace SunLong

set_option maxHeartbeats 650000
set_option maxRecDepth 5000
variable {k l : ℕ}

def rest (k l : ℕ) := k+3*period k l+k*Nat.sqrt ((k-1).factorial)
def total (k l : ℕ) := 256*31*(charge k l + rest k l)
def grid := (31 : ℕ).factorial
def star (k l : ℕ) := grid*(total k l/grid+1)

theorem Scale.sqrt_budget (h : Scale k l) :
    2^(2*k) ≤ Nat.sqrt ((k-1).factorial) := by
  apply Nat.le_sqrt.mpr
  rw [← pow_add,show 2*k+2*k=4*k by omega]
  exact h.mass_low

theorem plus_four (n : ℕ) (hn : 4 ≤ n) : n+4 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

theorem Scale.rest_budget (h : Scale k l) : rest k l * 2^costExponent k ≤ (k-1).factorial := by
  let Z := Nat.sqrt ((k-1).factorial)
  have a := h.hk
  have b := h.time_bounds.2
  have c := h.saving.2
  have kap : k+4 ≤ 2^k := plus_four k (by omega)
  have kZ : k ≤ Z :=
    (le_trans (Nat.le_add_right k 4) kap).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2*k)).trans h.sqrt_budget)
  have tZ : period k l ≤ Z := by
    rw [h.period_pow]
    exact (Nat.pow_le_pow_right (by decide) (by omega : timeExponent k l ≤ 2*k)).trans h.sqrt_budget
  have rZ : rest k l ≤ (k+4)*Z := by
    change k+3*period k l+k*Z ≤ (k+4)*Z
    rw [Nat.add_mul]
    omega
  have pZ : (k+4)*2^costExponent k ≤ Z := by
    calc
      _ ≤ 2^k * 2^k := Nat.mul_le_mul kap (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2^(2*k) := by rw [← pow_add, Nat.two_mul]
      _ ≤ Z := h.sqrt_budget
  calc
    _ ≤ (k+4)*Z*2^costExponent k := Nat.mul_le_mul_right _ rZ
    _ = (k+4)*2^costExponent k*Z := by rw [Nat.mul_right_comm]
    _ ≤ Z*Z := Nat.mul_le_mul_right _ pZ
    _ ≤ _ := Nat.sqrt_le _

theorem Scale.grid_budget (h : Scale k l) : grid * 2^costExponent k ≤ (k-1).factorial := by
  have a := h.hk
  have c := h.saving.2
  calc
    _ ≤ 2^113 * 2^costExponent k := Nat.mul_le_mul_right _ (by decide +kernel : grid ≤ 2^113)
    _ ≤ 2^(4*k) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := h.mass_low

theorem round_star (k l : ℕ) :
    total k l < star k l ∧ star k l ≤ total k l + grid ∧ grid ∣ star k l := by
  have pg : 0 < grid := Nat.factorial_pos _
  refine ⟨?_,?_,Nat.dvd_mul_right ..⟩
  · unfold star
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pg).mp (Nat.lt_succ_self _)
  · unfold star
    rw [Nat.mul_succ, Nat.mul_comm grid]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem Scale.star_budget (h : Scale k l) :
    star k l * 2^(costExponent k - 14) ≤ (k-1).factorial := by
  let M := (k-1).factorial
  let A := 2^costExponent k
  have large : 14 ≤ costExponent k := by have := h.saving.1; omega
  have q : star k l * A ≤ M * 2^14 := by
    calc
      _ ≤ (total k l + grid)*A := Nat.mul_le_mul_right _ (round_star k l).2.1
      _ = 256*31*(charge k l*A + rest k l*A) + grid*A := by unfold total; ring
      _ ≤ 256*31*(M+M) + M := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add h.charge_bound h.rest_budget)) h.grid_budget
      _ ≤ M*2^14 := by omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^14)
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel large]
  exact q

theorem Scale.star_pos (_h : Scale k l) : 0 < star k l :=
  lt_of_le_of_lt (Nat.zero_le _) (round_star k l).1

theorem Scale.star_le (h : Scale k l) : star k l ≤ (k-1).factorial := by
  have pos : 1 ≤ 2^(costExponent k-14) := Nat.pow_pos (by decide)
  exact (Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ pos).trans h.star_budget)

theorem Scale.star_cutoff (h : Scale k l) {U : ℕ} (hu : U ≤ 2^maxExponent k) :
    star k l * U * cutoff l ≤ (k-1).factorial := by
  have a := h.saving.1
  calc
    _ ≤ star k l * 2^maxExponent k * cutoff l :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ ≤ star k l * 2^(costExponent k-14) := by
      unfold cutoff
      rw [Nat.mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := h.star_budget

theorem Scale.start_small (h : Scale k l) : star k l < delay l ^ reserve k := by
  have a := h.star_budget.trans h.mass_high
  have d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h.exhaust
  have z := lt_of_le_of_lt a d
  rw [pow_add, Nat.mul_comm (2^(costExponent k-14)), pow_mul] at z
  exact Nat.lt_of_mul_lt_mul_right z

theorem bound_U {U : ℕ} (h : U^20 ≤ 2^(7*k)) : U ≤ 2^maxExponent k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
  rw [← pow_mul]
  exact h.trans (Nat.pow_le_pow_right (by decide) (by unfold maxExponent; omega))

#print axioms SunLong.Scale.start_small
#print axioms SunLong.Scale.star_cutoff
end SunLong
