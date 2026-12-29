import SunPlace21Core

/-!
# Exterior and terminal pairs for length 21

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Thirteen free positions suffice. First take the extreme positions.
If the remaining positions still contain two separated starts, use
them for the terminal pairs as usual. Otherwise both end pairs (0,1)
and (19,20) were free. Reserve these instead. The free remainder then
has at most two adjacency starts, which forces a wide enough span for
the exterior pair.
-/

namespace SunSpacing
open Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private theorem special {z : Pattern} {A : Finset ℕ}
    (hk : z.k = 21) (hp : z.P = 8) (hs : z.s = 1) (hd : z.D₀=2) (hg : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (fresh : ∀ i ∈ A, i ≤ 20) (many : 13 ≤ A.card) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 28 ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨p,q,pq,both,wide,inside⟩ := outside (many.trans' (by decide : 2 ≤ 13))
  have qp := fresh q (both.2 q (by simp))
  let B := A \ [p,q].toFinset
  have size : A.card ≤ B.card+2 := both.remaining
  have left : p+1 ≤ q-1 := by omega
  have adj := adjacency21 (A:=B) left (by
    intro i hi
    have x := inside i hi
    omega)
  obtain ⟨r,t,rt,ends,span,_⟩ := outside (by omega : 2 ≤ (starts B).card)
  obtain ⟨r₁,r₂⟩ := mem_filter.mp (ends.2 r (by simp))
  obtain ⟨t₁,t₂⟩ := mem_filter.mp (ends.2 t (by simp))
  by_cases far : r+2 ≤ t
  · have finish : Fresh B (four r (t-r)) := by
      rw [four,show r+(t-r)=t by omega]
      refine ⟨?_,?_⟩
      · simp
        omega
      · intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> assumption
    let C := B \ (four r (t-r)).toFinset
    have pay : B.card ≤ C.card+4 := finish.remaining
    obtain ⟨ys,len,order,ys_ok⟩ := nested21 (p:=p) (q:=q) (A:=C)
      hk hp hs hg budget (by omega) qp
      (fun _ hi => inside _ (mem_sdiff.mp hi).1) (by omega)
    have top := inside _ t₂
    exact ⟨⟨p,q⟩::ys,r,t-r,len,order,by omega,by omega,by omega,
      both.merge ((finish.merge ys_ok).perm List.perm_append_comm)⟩
  · have sc : (starts B).card ≤ 2 := by omega
    have eq : p=0 ∧ q=20 := by omega
    have one : 1 ∈ B := by
      by_contra notOne
      have bad := adjacency21 (A:=B) (by decide : 2 ≤ 19) (by
        intro i hi
        have x := inside i hi
        have y : i ≠ 1 := fun e => notOne (e ▸ hi)
        omega)
      omega
    have last : 19 ∈ B := by
      by_contra notLast
      have bad := adjacency21 (A:=B) (by decide : 1 ≤ 18) (by
        intro i hi
        have x := inside i hi
        have y : i ≠ 19 := fun e => notLast (e ▸ hi)
        omega)
      omega
    have fin : Fresh A (four 0 19) := by
      have h0 : 0 ∈ A := eq.1 ▸ both.2 p (by simp)
      have h1 : 1 ∈ A := (mem_sdiff.mp one).1
      have h19 : 19 ∈ A := (mem_sdiff.mp last).1
      have h20 : 20 ∈ A := eq.2 ▸ both.2 q (by simp)
      simp [Fresh,four,h0,h1,h19,h20]
    let C := A \ (four 0 19).toFinset
    have pay : A.card ≤ C.card+4 := fin.remaining
    have sub : C ⊆ B := by
      intro i hi
      obtain ⟨ia,ne⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨ia,?_⟩
      simp [four] at ne
      simp [eq.1,eq.2]
      omega
    have bound : (starts C).card ≤ 2 := by
      refine le_trans (card_le_card ?_) sc
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨sub a,sub b⟩
    obtain ⟨u,v,uv,chosen,_,smaller⟩ := outside (by omega : 2 ≤ C.card)
    have wide' := adjacency21 (A:=C) uv.le (by
      intro i hi
      by_cases iu : i=u
      · omega
      by_cases iv : i=v
      · omega
      have x := smaller i (mem_sdiff.mpr ⟨hi,by simp [iu,iv]⟩)
      omega)
    have vmax := fresh v (mem_sdiff.mp (chosen.2 v (by simp))).1
    let R := C \ [u,v].toFinset
    have amt : C.card ≤ R.card+2 := chosen.remaining
    obtain ⟨ys,len,order,ys_ok⟩ := nested21 (p:=u) (q:=v) (A:=R)
      hk hp hs hg budget (by omega) vmax smaller (by omega)
    exact ⟨⟨u,v⟩::ys,0,19,len,order,by omega,by decide,by omega,
      (fin.merge (chosen.merge ys_ok)).perm List.perm_append_comm⟩

theorem placement21 {z : Pattern} (ok : Enough21 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 28 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,hg,hd,normal|⟨hp,hs,h2⟩,budget⟩ := ok
  · obtain ⟨xs,p,D,len,sp,lo,_,hi,all⟩ := placement (z:=z) ⟨hg,hd,normal,budget⟩ nd inBounds few
    exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := special (A:=A)
      hk hp hs h2 hg budget (by
        intro i hi
        have t := mem_range.mp (mem_sdiff.mp hi).1
        omega) (by omega)
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

#print axioms SunSpacing.placement21
end SunSpacing
