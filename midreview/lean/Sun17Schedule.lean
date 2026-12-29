import Sun17Bridge
import SunStrong17
import SunRun

/-!
# Certifying the length 17 schedules

The numerical and geometric tests at each ordinary step are identical
to the 23–49 development. A direct induction on checked rows here uses
the extra spacing proof at length 17 and its own startup constants.
-/

namespace SunAt17
open SunSpacing SunAffine SunRouting SunTerminal SunMiddle SunGeo
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def head17 (z : Pattern) : List Row → Head
  | [] => ⟨cutoff17 z.k z.D₀,0,0⟩
  | r::_ => r.h

def sweep17 (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head17 z rs) && sweep17 z p (j+1) rs

def admissible (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ Strong17 z ∧ SunPack.plan17.lo ≤ z.D₀ ∧ z.D₀ ≤ 4 ∧
  z.s < n ∧ n ≤ z.s+z.J

instance (z : Pattern) (n : ℕ) : Decidable (admissible z n) := by
  unfold admissible
  infer_instance

def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (admissible z xs.length) && sweep17 z p 0 xs

private theorem steps {z : Pattern} {p : SunProfile.Grid} {u D j : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (ok : sweep17 z p j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal17 z.k u D z.D₀) (incoming z j r.h x) ms ∧
      Free z.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction rs generalizing j x xs r with
  | nil =>
    rw [sweep17] at ok
    have hx := seq.1
    have leg := row cert hs hx (endStep hx (by simpa using ends)) (Bool.and_eq_true_iff.mp ok).1
    let m := make z.k x x r (head17 z [])
    refine ⟨[m],⟨leg,le_rfl,?_⟩,?_,?_⟩
    · change (frame (head17 z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head17,frame,zero_mul,sub_zero]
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
      rw [sweep17] at ok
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

def starts (S lam twiceQ : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(lam : ℚ)*S/100 ∧
    h.trim=(twiceQ : ℚ)/200 ∧ twiceQ ≤ 100

instance (S lam twiceQ : ℕ) (h : Head) : Decidable (starts S lam twiceQ h) := by
  unfold starts
  infer_instance

def region (k S lam twiceQ : ℕ) : Region :=
  let L := (twiceQ : ℚ)*(k-1 : ℕ)/200
  ⟨(lam : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

private theorem budget {k m S e C Z lam twiceQ M : ℕ} (hm : 0 < m)
    (q : twiceQ ≤ 100) (h : Sun17Criterion.HighA k m S e C Z lam twiceQ M) :
    StartAt (region k (S-M) lam twiceQ) (k-1) S C Z m e M := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(lam : ℚ)*(S-M : ℕ) ≤ 100*S := by exact_mod_cast h.1
  have q' : (twiceQ : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-twiceQ : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-twiceQ : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨rfl,hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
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


theorem lower {k m S P lam twiceQ M : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (ran : Table) (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : starts (S-M) lam twiceQ (head17 z xs)) :
    Sun17Criterion.High k m S P lam twiceQ M := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize ran
  unfold test at ok
  obtain ⟨b,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,enough,startD,stopD,more,length⟩ := of_decide_eq_true b
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := strong17 enough nd bd (few.trans hc)
  have lim : 15 ≤ SunPack.plan17.hi := by decide +kernel
  have spaceOK : Room z.k u D z.D₀ := ⟨enough.1,room,startD,lo,stopD,hi.trans lim⟩
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u := u) (D := D) cert s tests seq (by omega) (by omega)
      let f := terminal17 z.k u D z.D₀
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
      obtain ⟨c,v,t,hq⟩ := show starts (S-M) lam twiceQ r.h from start
      have frameEq : incoming z 0 r.h x = region z.k (S-M) lam twiceQ := by
        dsimp [incoming,frame,w,region]
        simp only [c,v,t,zero_add,sub_zero]
        ring_nf
      rw [frameEq]
      exact budget hm hq h

#print axioms lower
end SunAt17
