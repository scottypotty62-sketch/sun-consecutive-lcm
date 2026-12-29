import SunPairing

/-!
# The interior pairs at length 21

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The two induction lemmas below specialize the same argument as the
private nested-pair lemmas in SunPairing. Here we need the construction
independently of the original placement bound, since the terminal
pairs may be reserved before the exterior pair.
-/

namespace SunSpacing
open Finset
set_option maxHeartbeats 900000

/-- One exceptional geometry, in addition to the usual spacing test. -/
def Enough21 (z : Pattern) : Prop :=
  z.k = 21 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
    (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ (z.P = 8 ∧ z.s = 1 ∧ z.D₀ = 2)) ∧
    2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

instance (z : Pattern) : Decidable (Enough21 z) := by unfold Enough21;infer_instance

private theorem extend21 {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

private theorem inner21 {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend21 le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

/-- A translated interval form of the adjacency count. -/
theorem adjacency21 {A : Finset ℕ} {a b : ℕ} (order : a ≤ b)
    (inside : ∀ i ∈ A, a ≤ i ∧ i ≤ b) :
    2*A.card+a ≤ b+2+(starts A).card := by
  have strip : Strip (a+b+1) a A := by
    intro i hi
    obtain ⟨l,u⟩ := inside i hi
    exact ⟨l,by omega⟩
  have w := startCount (by omega : 2*a ≤ a+b+1) strip
  omega

theorem nested21 {z : Pattern} {p q : ℕ} {A : Finset ℕ}
    (hk : z.k = 21) (hp : z.P = 8) (hs : z.s = 1) (hg : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (width : p+12 ≤ q) (endq : q ≤ 20)
    (after : ∀ i ∈ A, p < i ∧ i < q) (many : 7 ≤ A.card) :
    ∃ ys : List Pair, (⟨p,q⟩::ys).length = z.s+z.J ∧
      Sequence z 0 (⟨p,q⟩::ys) ∧ Fresh A (sites ys) := by
  have strip : Strip z.k z.s A := by
    intro i hi
    obtain ⟨a,b⟩ := after i hi
    omega
  obtain ⟨ys,len,ord,fresh⟩ := inner21 (z:=z) hg strip
    (by omega : 2*z.J+z.g ≤ A.card+1)
  have good : Zone z 0 ⟨p,q⟩ := by dsimp [Zone]; omega
  have link : ∀ y ∈ ys, Links z 0 ⟨p,q⟩ y := by
    intro y hy
    obtain ⟨a,b⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(after _ (fresh.2 _ a)).1,(after _ (fresh.2 _ b)).2⟩
  rw [hs] at ord
  exact ⟨ys,by simp;omega,⟨good,link,ord⟩,fresh⟩

#print axioms SunSpacing.nested21
end SunSpacing
