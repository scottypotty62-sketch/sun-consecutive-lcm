import SunGapKernel
import SunPlacement20
import Mathlib.Data.Finset.Sort

/-!
# Lifting a compressed gap witness to the actual positions

Compression replaces each positive consecutive difference by one
when it is one, and by two otherwise. Exact adjacency is preserved.
Every span in the compressed sequence is a lower bound for its
uncompressed counterpart.
-/

namespace SunGaps
open Finset SunSpacing
set_option maxHeartbeats 1400000

def Fit (x : ℕ → ℕ) (m n : ℕ) : Prop :=
  ∀ i < n, x i + pos m (i+1) ≤ x (i+1) + pos m i ∧
    (pos m (i+1) = pos m i + 1 → x (i+1) = x i + 1)

theorem capture {n : ℕ} {x : ℕ → ℕ} (inc : ∀ i < n, x i < x (i+1)) :
    ∃ m, m < 2^n ∧ Fit x m n := by
  induction n generalizing x with
  | zero => exact ⟨0,by decide,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m,small,ok⟩ := ih (x:=fun i => x (i+1)) (fun i hi => inc _ (by omega))
    let b := if x 1 = x 0 + 1 then 0 else 1
    have bb : b ≤ 1 := by unfold b;split <;> omega
    refine ⟨2*m+b,by rw [pow_succ];omega,?_⟩
    have div : (2*m+b)/2=m := by omega
    have digit : (2*m+b)%2=b := by omega
    intro i hi
    cases i with
    | zero =>
      have start := inc 0 (by omega)
      change x 0 < x 1 at start
      simp only [Nat.zero_add,pos,digit]
      unfold b
      split <;> omega
    | succ i =>
      have h := ok i (by omega)
      dsimp only at h
      have eq (j : ℕ) : pos (2*m+b) (j+1) = 1+(2*m+b)%2+pos m j := by rw [pos,div]
      rw [eq (i+1),eq i]
      omega

theorem Fit.span {n m : ℕ} {x : ℕ → ℕ} (ok : Fit x m n)
    {i j : ℕ} (lo : i ≤ j) (hi : j ≤ n) : x i + pos m j ≤ x j + pos m i := by
  induction j with
  | zero => have e : i=0 := by omega
            rw [e]
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    have s := ih (by omega) (by omega)
    have r := (ok j (by omega)).1
    omega

theorem gather {A : Finset ℕ} {n : ℕ} (many : n+1 ≤ A.card) :
    ∃ x : ℕ → ℕ, (∀ i ≤ n, x i ∈ A) ∧
      (∀ i j, i < j → j ≤ n → x i < x j) := by
  let x := fun i : ℕ => if h : i < A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else 0
  refine ⟨x,?_,?_⟩
  · intro i hi
    rw [show x i = A.orderEmbOfFin rfl ⟨i,by omega⟩ by simp [x,show i < A.card by omega]]
    exact orderEmbOfFin_mem _ _ _
  · intro i j ij jn
    dsimp only [x]
    rw [dif_pos (by omega : i < A.card),dif_pos (by omega : j < A.card)]
    exact (A.orderEmbOfFin rfl).strictMono ij

#print axioms SunGaps.capture
#print axioms SunGaps.gather
end SunGaps
