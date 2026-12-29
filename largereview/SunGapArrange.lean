import SunGapLift

/-!
# Realizing a certified pair reservation

First peel the one or two surviving extreme pairs. The four ranks
retained by the certificate imply the claimed lower bounds on their
spans. The interior construction uses the usual nesting lemma.
-/
namespace SunGaps
open SunSpacing Finset
set_option maxHeartbeats 1900000

theorem arrange {A : Finset ℕ} {z : Pattern}
    (rich : z.P+8 ≤ z.k) (mode : z.s = 1 ∨ z.s = 2) {d : ℕ} (adj : z.D₀ ≤ d)
    (picked : Lifted A (z.k-z.P-1) d) (positive : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (room : z.k ≤ A.card+z.P) (bounds : ∀ i ∈ A, i < z.k) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨t,D,d2,res,p,q,r,s,hp,hq,hr,hs,pq,qr,rs,w,w'⟩ := picked
  have endD := bounds _ (res.2 (t+D+1) (by simp [four]))
  let C := A \ (four t D).toFinset
  have nc : A.card ≤ C.card+4 := res.remaining
  obtain ⟨a,b,ab,first,_,inC⟩ := outside (by omega : 2 ≤ C.card)
  have bc := first.2 b (by simp)
  have bk := bounds b (mem_sdiff.mp bc).1
  let R := C \ [a,b].toFinset
  have nr : C.card ≤ R.card+2 := first.remaining
  obtain ⟨u,v,uv,second,_,inR⟩ := outside (by omega : 2 ≤ R.card)
  have low := (close20 ab inC p hp).1
  have high := (close20 ab inC s hs).2
  have keepQ : q ∈ R := mem_sdiff.mpr ⟨hq,by simp;omega⟩
  have keepR : r ∈ R := mem_sdiff.mpr ⟨hr,by simp;omega⟩
  have width : a+z.k ≤ b+z.P+1 := by omega
  have width' : u+z.k ≤ v+z.P+3 := by
    have l := (close20 uv inR q keepQ).1
    have h := (close20 uv inR r keepR).2
    omega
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


theorem place {z : Pattern} (positive : 1 ≤ z.g) (adj : 2 ≤ z.D₀)
    (space : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z ∨
       z.P+8 ≤ z.k ∧ (z.s = 1 ∨ z.s = 2) ∧ ∃ d, z.D₀ ≤ d ∧ Covered z.k (z.k-z.P-1) d 0 (2^(z.k-z.P-1)))
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  rcases space with normal|extra|⟨rich,mode,d,lo,cert⟩
  · exact extraPlacement positive adj (Or.inl normal) budget nd inBounds few
  · exact extraPlacement positive adj (Or.inr extra) budget nd inBounds few
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    have small : ∀ i ∈ A, i < z.k := fun _ hi => mem_range.mp (mem_sdiff.mp hi).1
    have select := lift cert (by omega : z.k-z.P-1+1 ≤ A.card) small
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := arrange
      rich mode lo select positive budget (by omega) small
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

#print axioms SunGaps.place
end SunGaps
