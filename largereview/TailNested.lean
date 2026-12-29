import TailRank
import TailStatement

/-!
# Pairs ordered from the middle outwards

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Use the lowest and highest J free sites in sorted order. Duplicate
the final pair at index J for the destination of the final step.
-/

namespace SunTail
open Finset SunLong
set_option maxHeartbeats 650000

variable {k r g J : ℕ} {Z : Finset ℕ}

def ranked (Z : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < Z.card then Z.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem ranked_mem {i : ℕ} (hi : i < Z.card) : ranked Z i ∈ Z := by
  rw [ranked,dif_pos hi]
  exact orderEmbOfFin_mem .. 

theorem ranked_lt {i j : ℕ} (lt : i < j) (hi : j < Z.card) :
    ranked Z i < ranked Z j := by
  rw [ranked,ranked,dif_pos (lt.trans hi),dif_pos hi]
  exact (Z.orderEmbOfFin rfl).strictMono lt

theorem ranked_gap {i j : ℕ} (le : i ≤ j) (hi : j < Z.card) :
    ranked Z i + (j-i) ≤ ranked Z j := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have a := ranked_lt (Nat.lt_succ_self _) hi
    change ranked Z j < ranked Z (j+1) at a
    have b := ih (by omega)
    omega

structure Nested (k g J : ℕ) (Z : Finset ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  loc : ∀ i, i ≤ J → p i ∈ Z ∧ q i ∈ Z
  bound : ∀ i, i ≤ J → p i < q i ∧ q i < k
  width : ∀ i, i < J → p i + (g+2*i) ≤ q i
  next : ∀ i, i < J → p (i+1) ≤ p i ∧ q i ≤ q (i+1)
  out : ∀ i j, i < j → j < J → p j < p i ∧ q i < q j

theorem nest (gp : 0 < g) (jp : 0 < J) (sites : 2*J+g-1 ≤ Z.card)
    (zk : ∀ i ∈ Z, i < k) : Nonempty (Nested k g J Z) := by
  let u (i : ℕ) := J-1-i
  let v (i : ℕ) := Z.card-1-u i
  have uv (i : ℕ) : u i < v i ∧ v i < Z.card := by unfold v u; omega
  have mono (i j : ℕ) (a : i < j) (b : j < J) :
      ranked Z (u j) < ranked Z (u i) ∧ ranked Z (v i) < ranked Z (v j) := by
    exact ⟨ranked_lt (by unfold u; omega) ((uv i).1.trans (uv i).2),
      ranked_lt (by unfold v u; omega) (uv j).2⟩
  refine ⟨⟨fun i => ranked Z (u i), fun i => ranked Z (v i),?_,?_,?_,?_,mono⟩⟩
  · intro i _
    exact ⟨ranked_mem ((uv i).1.trans (uv i).2),ranked_mem (uv i).2⟩
  · intro i _
    exact ⟨ranked_lt (uv i).1 (uv i).2,zk _ (ranked_mem (uv i).2)⟩
  · intro i hi
    exact le_trans (Nat.add_le_add_left (by unfold v u; omega : g+2*i ≤ v i-u i) _)
      (ranked_gap (uv i).1.le (uv i).2)
  · intro i hi
    by_cases last : i+1=J
    · have a : u (i+1) = u i := by unfold u; omega
      have b : v (i+1) = v i := by unfold v; rw [a]
      exact ⟨le_of_eq (congrArg (ranked Z) a),le_of_eq (congrArg (ranked Z) b.symm)⟩
    · obtain ⟨a,b⟩ := mono i (i+1) (by omega) (by omega)
      exact ⟨a.le,b.le⟩

theorem middle {i : ℕ} (hi : i < k) :
    (k/2).factorial*(k-1-k/2).factorial ≤ available k r i := by
  let j : Fin k := ⟨i,hi⟩
  have av := avail_dvd r hi
  have use : SunBlock.cap j ≤ available k r i := by
    refine Nat.le_of_dvd (Nat.pos_of_dvd_of_pos av (Nat.factorial_pos _)) ?_
    rw [avail_eq r j]
    exact SunDefects.cap_dvd j
  refine le_trans ?_ use
  change _ ≤ i.factorial*(k-1-i).factorial
  by_cases h : i ≤ k-1-i
  · exact SunStart.opposite_bound (by omega) (by omega)
  · have a := SunStart.opposite_bound (n:=k-1) (i:=k/2) (h:=k-1-i) (by omega) (by omega)
    rw [show k-1-(k-1-i)=i by omega,Nat.mul_comm (k-1-i).factorial] at a
    exact a

#print axioms SunTail.nest
#print axioms SunTail.middle
end SunTail
