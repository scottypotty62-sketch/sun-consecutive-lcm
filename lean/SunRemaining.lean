import SunExact
import SunRange

/-!
# A finite sufficient condition for both LCM questions

All quantifiers in the outstanding witness test are explicitly finite. The
window is a worst-case envelope, much too large for naive enumeration.
The represented sum itself bounds the starting integer of a witness.
No equivalence with arbitrary representations is claimed.
-/
open Finset OMA.S_mo_507228_c2 OMA.R_mo_507228_c2_R2

namespace SunRemaining

theorem extremes (k : ℕ) (hk : 3 ≤ k) (e : k ≤ 11 ∨ 4096 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  rcases e with h|h
  · exact SunExact.short hk h n
  · exact SunRange.exact_large k h n

def mult (k : ℕ) := (Icc 1 (k-1).factorial).lcm id
def period (k : ℕ) := mult k * ((k-1).factorial * (Icc 1 (k-1)).lcm id)

/-- A single finite box at length k. Its period is not intended for enumeration. -/
def Box (k : ℕ) : Prop :=
  let M := (k-1).factorial
  ∀ z : Fin (period k),
    let n := k.factorial+z.val
    ∃ r : Fin (n+1), 0 < r.val ∧ ∃ a : Fin k → Fin (M+1),
      (∀ i, 0 < (a i).val ∧ (a i).val ∣ M) ∧ (∑ i, (a i).val) ≤ M ∧
      (∑ i, (a i).val*(r.val+i.val)) = n ∧
      univ.lcm (fun i => (a i).val*(r.val+i.val)) =
        ∏ i : Fin k, (r.val+i.val)

/-- The only lengths in this test are 12 through 4095. -/
def Task : Prop := ∀ k : Fin 4096, 12 ≤ k.val → Box k.val

theorem from_box {k : ℕ} (hk : 3 ≤ k) (h : Box k) : SunExact.ExactAt k := by
  apply SunExact.exact_of_tail hk
  have hc : 0 < mult k := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr fun i hi => (show 0 < i from (mem_Icc.mp hi).1).ne')
  intro n hn
  suffices raw : ∀ m, k.factorial ≤ m → m < k.factorial+period k →
      ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
        (∀ i, 0 < a i ∧ a i ∣ (k-1).factorial) ∧
        (∑ i, a i) ∣ mult k ∧ (∑ i, a i) ≤ (k-1).factorial ∧
        (∑ i, a i*(r+i.val)) = m ∧
        univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val) by
    obtain ⟨r,hr,a,ha,_,total,lcm⟩ := lift_window k k.factorial (k-1).factorial
      (k-1).factorial (mult k) (Nat.factorial_pos _) hc raw n hn
    exact ⟨r,hr,fun i => a i*(r+i.val),fun i => Nat.mul_pos (ha i)
      (Nat.add_pos_left hr _),total,lcm⟩
  intro m lo hi
  have t := h ⟨m-k.factorial, by omega⟩
  dsimp only at t
  rw [Nat.add_sub_of_le lo] at t
  obtain ⟨r,hr,a,ha,c,u,v⟩ := t
  refine ⟨r.val,hr,fun i => (a i).val,ha,?_,c,u,v⟩
  have pos : 0 < ∑ i, (a i).val := (ha ⟨0,by omega⟩).1.trans_le
    (Finset.single_le_sum (f := fun i => (a i).val) (fun i _ => Nat.zero_le _) (mem_univ _))
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨pos,c⟩)

theorem conditional_exact (t : Task) {k : ℕ} (hk : 3 ≤ k) : SunExact.ExactAt k := by
  rcases le_or_gt k 11 with s|s
  · exact SunExact.short hk s
  rcases le_or_gt 4096 k with l|l
  · exact SunLong.exact_large l
  exact from_box hk (t ⟨k,l⟩ s)

theorem conditional (t : Task) : Question :=
  SunRange.from_finite (fun _ hk _ => conditional_exact t hk)

end SunRemaining
#print axioms SunRemaining.extremes
#print axioms SunRemaining.from_box
#print axioms SunRemaining.conditional
