import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Integer parameters for a single-region schedule

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
This variant concerns only k ≥ 4096. All large-step pairs are exterior,
with a common center, radius and contraction. The digit count and the
number of sites used on each side are fixed before choosing the block.
-/

namespace SunLong

set_option maxHeartbeats 650000
set_option maxRecDepth 5000

structure Scale (k l : ℕ) : Prop where
  big : 12 ≤ l
  lo : 2^l ≤ k
  hi : k < 2^(l+1)

def costExponent (k : ℕ) := 2*((k-1)/4)
def maxExponent (k : ℕ) := (7*k+19)/20
def radix (l : ℕ) := 2^(l-4)
def nd (k l : ℕ) := (maxExponent k+11+(l+1)+(l-4)-1)/(l-4)
def timeExponent (k l : ℕ) := (l-4)*nd k l
def period (k l : ℕ) := radix l ^ nd k l
def reserve (k : ℕ) := (13*k+49)/50
def edge (k : ℕ) := 49*k/100
def delay (l : ℕ) := 2^(4*l-3)
def precision (l : ℕ) := 2^(4*(l+1))
def cutoff (l : ℕ) := 2^(42*l)
def common (k : ℕ) := ((k-1)/2).factorial
def index (k l : ℕ) := k/2-1-2^(l+1)/32

variable {k l : ℕ}

theorem find_scale (h : 4096 ≤ k) : ∃ l, Scale k l := by
  let l := Nat.log 2 k
  have a : 2^l ≤ k := Nat.pow_log_le_self _ (by omega)
  have b : k < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have c : 12 ≤ l := by
    by_contra hc
    have e : 2^(l+1) ≤ 2^12 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨l,c,a,b⟩

theorem Scale.hk (h : Scale k l) : 4096 ≤ k :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h.big).trans h.lo

theorem Scale.room (h : Scale k l) : 300*l+400 ≤ k := by
  refine le_trans ?_ h.lo
  have big := h.big
  clear h
  induction l,big using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

theorem Scale.index_bounds (h : Scale k l) :
    (k-1)/4 ≤ index k l ∧ index k l ≤ (k-1)/2 := by
  have a := h.lo
  unfold index
  rw [pow_succ]
  have := h.hk
  omega

theorem Scale.saving (h : Scale k l) :
    maxExponent k + 42*l + 14 ≤ costExponent k ∧ 2*costExponent k ≤ k := by
  have := h.room
  unfold costExponent maxExponent
  omega

theorem Scale.radix_size (h : Scale k l) :
    2 ≤ radix l ∧ 2 * radix l ≤ (k-1)/4/2 + 1 ∧ radix l < k := by
  have b := h.big
  have c : 2 ≤ radix l :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ l-4 by omega)
  have e : 16 * radix l ≤ k := by
    calc
      _ = 2^(4+(l-4)) := (pow_add 2 4 (l-4)).symm
      _ = 2^l := by rw [Nat.add_sub_cancel' (by omega : 4 ≤ l)]
      _ ≤ _ := h.lo
  omega

theorem Scale.time_bounds (h : Scale k l) :
    maxExponent k + 11+(l+1) ≤ timeExponent k l ∧
    100 * timeExponent k l ≤ 36*k := by
  have b := h.big
  have r := h.room
  have pos : 0 < l-4 := by omega
  have eq := Nat.div_add_mod (maxExponent k+11+(l+1)+(l-4)-1) (l-4)
  have md := Nat.mod_lt (maxExponent k+11+(l+1)+(l-4)-1) pos
  have e : maxExponent k+11+(l+1) ≤ timeExponent k l ∧
      timeExponent k l ≤ maxExponent k+11+(l+1)+(l-4)-1 := by
    unfold timeExponent nd
    omega
  unfold maxExponent at e ⊢
  omega

theorem Scale.count (h : Scale k l) :
    0 < nd k l ∧ 200*nd k l ≤ 9*k ∧ timeExponent k l ≤ (k-1)/4 + (k-1)/4/2 := by
  obtain ⟨a,b⟩ := h.time_bounds
  have c := h.big
  have d := h.hk
  have e : 8*nd k l ≤ timeExponent k l :=
    Nat.mul_le_mul_right _ (by omega : 8 ≤ l-4)
  have pos : 0 < nd k l := by
    by_contra hn
    have z : nd k l = 0 := by omega
    unfold timeExponent at a
    rw [z,Nat.mul_zero] at a
    omega
  omega

theorem Scale.free (h : Scale k l) (f : ℕ) (hf : 25*f ≤ 4*k) :
    2*(f + nd k l + 1) + 1 < k/2 ∧
    f + nd k l + 1 + k/42 + reserve k ≤ edge k := by
  have a := h.count.2.1
  have c := h.hk
  unfold reserve edge
  omega

theorem Scale.period_pow (_h : Scale k l) : period k l = 2^timeExponent k l := by
  unfold period radix timeExponent
  rw [pow_mul]

theorem Scale.time_lower (h : Scale k l) {V : ℕ} (hv : V ≤ 2^maxExponent k) :
    2000*k*V ≤ period k l := by
  calc
    _ ≤ (2^11 * 2^(l+1)) * 2^maxExponent k :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) h.hi.le) hv
    _ = 2^(maxExponent k+11+(l+1)) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := by rw [h.period_pow]; exact Nat.pow_le_pow_right (by decide) h.time_bounds.1

theorem Scale.shrink (h : Scale k l) : 128 * delay l = precision l ∧ 127000 ≤ precision l := by
  have a := h.big
  constructor
  · change 2^7 * 2^(4*l-3) = 2^(4*(l+1))
    rw [← pow_add]
    congr 1
    omega
  · exact (show 127000 ≤ 2^17 by decide).trans
      (Nat.pow_le_pow_right (by decide) (show 17 ≤ 4*(l+1) by omega))

theorem Scale.exhaust (h : Scale k l) :
    l*(k-1) < costExponent k - 14 + (4*l-3) * reserve k := by
  have a := h.big
  have b := h.hk
  have c : k ≤ 4*reserve k := by unfold reserve; omega
  have d := Nat.mul_le_mul_right (4*reserve k-k) a
  have e : l*(4*reserve k-k) = 4*l*reserve k - l*k := by
    rw [Nat.mul_sub, Nat.mul_left_comm, ← Nat.mul_assoc]
  rw [e] at d
  have f := Nat.mul_le_mul_left l c
  rw [Nat.mul_left_comm l 4, ← Nat.mul_assoc] at f
  rw [Nat.sub_mul]
  have g := Nat.mul_le_mul_left l (Nat.sub_le k 1)
  have j : 12*(4*reserve k-k) + 3*reserve k + 14 < costExponent k + 12*(4*reserve k-k)*2 := by
    unfold reserve costExponent
    omega
  omega

#print axioms SunLong.Scale.exhaust
#print axioms SunLong.Scale.time_lower
#print axioms SunLong.Scale.free
end SunLong
