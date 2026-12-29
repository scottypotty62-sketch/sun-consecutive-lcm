import SunTokens
import TailStatement

/-!
# Checking packed two-region paths

Each hexadecimal digit names a cyclic row and an orientation, read from
right to left. The length of the path is supplied separately. The time
ratio is determined by the position. The proof needs only the conditions
of Step and Scalar, not the method by which paths were found.
-/

namespace SunTail

instance stepDec (k s g i A X V f : ℕ) : Decidable (Step k s g i A X V f) := by
  unfold Step
  by_cases a : i < s
  · rw [if_pos a]
    by_cases b : i+1 < s
    · rw [if_pos b]; infer_instance
    · rw [if_neg b]; infer_instance
  · rw [if_neg a]
    infer_instance

def shrink (k s g i : ℕ) : ℕ :=
  if i < s then (if i+1 < s then 10 else (4*k+g-1)/g) else 2

def path (k G T s g J t : ℕ) (D : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, A => decide (2*k*A+2 ≤ T)
  | n+1, c, i, A =>
    let f := shrink k s g i
    let R := tile (c%16)
    decide (i < s+J ∧ R.B * 2^t ∣ G ∧ Step k s g i A R.X R.V f ∧ A*R.U ≤ D i) &&
      path k G T s g J t D n (c/16) (i+1) (f*A/R.X)

theorem path_ok {k G T s g J t n c i A : ℕ} {D : ℕ → ℕ} (kt : k ≤ 2^t)
    (h : path k G T s g J t D n c i A = true) :
    Scalar k G T s g J D i A := by
  induction n generalizing c i A with
  | zero =>
    simp only [path,decide_eq_true_eq] at h
    exact Scalar.done h
  | succ n ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨room,dv,leg,fit⟩,ok⟩ := h
    exact Scalar.step room (tile_ok kt dv) leg fit (ih ok)

def routes (k G T s g J t S : ℕ) (D : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | d::ds, row::rest =>
    path k G T s g J t D row.1 row.2 0 (S/d) && routes k G T s g J t S D ds rest

theorem routes_ok {k G T s g J t S : ℕ} {D : ℕ → ℕ} {ds : List ℕ} {rows : List (ℕ × ℕ)}
    (kt : k ≤ 2^t) (h : routes k G T s g J t S D ds rows = true) :
    ∀ d : ℕ, d ∈ ds → Scalar k G T s g J D 0 (S/d) := by
  induction ds generalizing rows with
  | nil => simp
  | cons d ds ih =>
    cases rows with
    | nil => simp [routes] at h
    | cons x xs =>
      simp only [routes,Bool.and_eq_true] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact path_ok kt h.1
      · exact ih h.2 y hm

end SunTail
#print axioms SunTail.routes_ok
