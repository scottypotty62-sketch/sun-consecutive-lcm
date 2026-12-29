import Sun20Bridge
import SunPlacement20
import SunRun

/-!
# Certifying the length 20 schedules

The numerical and geometric tests at each ordinary step are identical
to the 23–49 development. A direct induction on checked rows here uses
the extra spacing proof at length 20 and its own startup constants.
-/

namespace SunAt20
open SunSpacing SunAffine SunRouting SunTerminal SunMiddle SunGeo
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def head20 (z : Pattern) : List Row → Head
  | [] => ⟨cutoff20 z.k z.D₀,0,0⟩
  | r::_ => r.h

def sweep20 (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head20 z rs) && sweep20 z p (j+1) rs

def admissible (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ Enough20 z ∧ SunPack.plan20.lo ≤ z.D₀ ∧ z.D₀ ≤ 4 ∧
  z.s < n ∧ n ≤ z.s+z.J

instance (z : Pattern) (n : ℕ) : Decidable (admissible z n) := by
  unfold admissible
  infer_instance

def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (admissible z xs.length) && sweep20 z p 0 xs

private theorem steps {z : Pattern} {p : SunProfile.Grid} {u D j : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (ok : sweep20 z p j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal20 z.k u D z.D₀) (incoming z j r.h x) ms ∧
      Free z.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction rs generalizing j x xs r with
  | nil =>
    rw [sweep20] at ok
    have hx := seq.1
    have leg := row cert hs hx (endStep hx (by simpa using ends)) (Bool.and_eq_true_iff.mp ok).1
    let m := make z.k x x r (head20 z [])
    refine ⟨[m],⟨leg,le_rfl,?_⟩,?_,?_⟩
    · change (frame (head20 z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head20,frame,zero_mul,sub_zero]
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)
    · intro s h
      rw [List.mem_singleton] at h
      subst s
      exact ⟨SunProfile.fits rfl,SunProfile.fits rfl⟩
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | cons v vs ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      rw [sweep20] at ok
      obtain ⟨test,passed⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hx,links,tail⟩ := seq
      obtain ⟨ms,valid,free,sub⟩ := ih passed tail (by simpa using length)
        (by simp only [List.length_cons] at ends;omega)
      have leg := row cert hs hx (follow tail.1 (links y List.mem_cons_self)) test
      let m := make z.k x y r v.h
      have eq : m.dest = incoming z (j+1) v.h y := by
        dsimp [incoming]
        rfl
      refine ⟨m::ms,⟨leg,by rw [eq];exact valid⟩,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with rfl|ht
        · exact ⟨SunProfile.fits rfl,SunProfile.fits rfl⟩
        · exact free _ ht
      · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

def starts (k m S : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(Sun20Criterion.lam k m : ℚ)*S/100 ∧
    h.trim=(Sun20Criterion.twiceQ k m : ℚ)/200

instance (k m S : ℕ) (h : Head) : Decidable (starts k m S h) := by
  unfold starts
  infer_instance

def region (k m S : ℕ) : Region :=
  let L := (Sun20Criterion.twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(Sun20Criterion.lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

private theorem budget {k m S e C Z : ℕ} (hm : 0 < m) (h : Sun20Criterion.A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(Sun20Criterion.lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : Sun20Criterion.twiceQ k m ≤ 100 := by unfold Sun20Criterion.twiceQ; split_ifs <;> decide
  have q' : (Sun20Criterion.twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-Sun20Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-Sun20Criterion.twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]

theorem lower {k m S P : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (ran : Table) (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : starts k m S (head20 z xs)) :
    Sun20Criterion.Local k m S P := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize ran
  unfold test at ok
  obtain ⟨b,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,enough,startD,stopD,more,length⟩ := of_decide_eq_true b
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := placement20 enough nd bd (few.trans hc)
  have lim : 18 ≤ SunPack.plan20.hi := by decide +kernel
  have spaceOK : Room z.k u D z.D₀ := ⟨enough.1,room,startD,lo,stopD,hi.trans lim⟩
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u := u) (D := D) cert s tests seq (by omega) (by omega)
      let f := terminal20 z.k u D z.D₀
      let flex := (slots f ms).map (fun t => t.site)
      have parts : flex.Sublist (sites (x::ys) ++ four u D) := by
        rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
        exact sub.append_right _
      have picked := parts.append_left paid
      have fresh : (paid++flex).Nodup := all.1.sublist picked
      have good : ∀ i ∈ paid++flex, i < z.k :=
        fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
      let us := SunFill.vacant z.k (paid++flex)
      have perm : (paid++us++flex).Perm (List.range z.k) := by
        apply List.Perm.trans (List.perm_append_comm.append_right flex)
        rw [List.append_assoc]
        exact SunFill.complete fresh good
      refine ⟨u,D,z.D₀,us,incoming z 0 r.h x,ms,spaceOK,perm,free,?_,valid⟩
      obtain ⟨c,v,t⟩ := show starts z.k m S r.h from start
      have frameEq : incoming z 0 r.h x = region z.k m S := by
        dsimp [incoming,frame,w,region]
        simp only [c,v,t,zero_add,sub_zero]
        ring_nf
      rw [frameEq]
      exact budget hm h

#print axioms lower
end SunAt20
