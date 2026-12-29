import SunWidths20

/-!
# Placements at lengths twenty and nineteen

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.

We use the same nested construction as SunPairing once the terminal
pairs have been reserved. The exterior width bounds come from
SunSpacing.widths20 instead of the usual cardinality argument.
-/

namespace SunSpacing
open Finset
set_option maxHeartbeats 1400000

def Extra (z : Pattern) : Prop :=
  z.k ≤ 20 ∧ z.P+12 ≤ z.k ∧ z.D₀ = 2 ∧ (z.s = 1 ∨ z.s = 2)

instance (z : Pattern) : Decidable (Extra z) := by unfold Extra; infer_instance

def Enough20 (z : Pattern) : Prop :=
  z.k = 20 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
  (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z) ∧ 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

instance (z : Pattern) : Decidable (Enough20 z) := by unfold Enough20; infer_instance

private theorem extend20 {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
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

theorem nested {A : Finset ℕ} {z : Pattern} {n : ℕ}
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
    refine ⟨xs++[x],by simp [len],extend20 le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm


theorem exceptional {A : Finset ℕ} {z : Pattern}
    (extra : Extra z) (positive : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (room : z.k ≤ A.card+z.P) (bounds : ∀ i ∈ A, i < z.k) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨top,wide,adj,mode⟩ := extra
  have count : 12 ≤ A.card := by omega
  obtain ⟨t,D,d2,res,span⟩ := widths20 count (fun i hi => by have := bounds i hi;omega)
  have endD := bounds _ (res.2 (t+D+1) (by simp [four]))
  let C := A \ (four t D).toFinset
  have nc : A.card ≤ C.card+4 := res.remaining
  obtain ⟨a,b,ab,first,_,inC⟩ := outside (by omega : 2 ≤ C.card)
  have ac := first.2 a (by simp)
  have bc := first.2 b (by simp)
  have bk := bounds b (mem_sdiff.mp bc).1
  let R := C \ [a,b].toFinset
  have nr : C.card ≤ R.card+2 := first.remaining
  obtain ⟨u,v,uv,second,_,inR⟩ := outside (by omega : 2 ≤ R.card)
  obtain ⟨width,width'⟩ := span a b ab ac bc (close20 ab inC) u v uv (close20 uv inR)
  have z0 : Zone z 0 ⟨a,b⟩ := by dsimp [Zone];omega
  have links : ∀ xs : List Pair, Fresh R (sites xs) → ∀ y ∈ xs, Links z 0 ⟨a,b⟩ y := by
    intro xs good y hy
    obtain ⟨p,q⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(inC _ (good.2 _ p)).1,(inC _ (good.2 _ q)).2⟩
  rcases mode with mode|mode
  · have strip : Strip z.k z.s R := by
      intro i hi
      have h := inC i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ R.card+1)
    rw [mode] at seq
    exact ⟨⟨a,b⟩::xs,t,D,by simp;omega,⟨z0,links xs all,seq⟩,by omega,by omega,by omega,
      (res.merge (first.merge all)).perm List.perm_append_comm⟩
  · have au := inC u (second.2 u (by simp))
    have bv := inC v (second.2 v (by simp))
    let B := R \ [u,v].toFinset
    have nb : R.card ≤ B.card+2 := second.remaining
    have strip : Strip z.k z.s B := by
      intro i hi
      have h := inR i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ B.card+1)
    rw [mode] at seq
    have z1 : Zone z 1 ⟨u,v⟩ := by dsimp [Zone];omega
    have link1 : ∀ y ∈ xs, Links z 1 ⟨u,v⟩ y := by
      intro y hy
      obtain ⟨p,q⟩ := members hy
      rw [Links,if_pos (by omega)]
      exact ⟨(inR _ (all.2 _ p)).1,(inR _ (all.2 _ q)).2⟩
    have both : Fresh R (sites (⟨u,v⟩::xs)) := second.merge all
    exact ⟨⟨a,b⟩::⟨u,v⟩::xs,t,D,by simp;omega,⟨z0,links _ both,z1,link1,seq⟩,
      by omega,by omega,by omega,(res.merge (first.merge both)).perm List.perm_append_comm⟩

theorem extraPlacement {z : Pattern} (positive : 1 ≤ z.g) (adj : 2 ≤ z.D₀)
    (space : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  rcases space with normal|extra
  · obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := placement (z:=z) ⟨positive,adj,normal,budget⟩ nd inBounds few
    exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := exceptional (A:=A)
      extra positive budget (by omega) (fun _ hi => mem_range.mp (mem_sdiff.mp hi).1)
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

theorem placement20 {z : Pattern} (ok : Enough20 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 18 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,positive,adj,space,budget⟩ := ok
  obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := extraPlacement positive adj space budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩

#print axioms SunSpacing.placement20
end SunSpacing
