import SunPairing
import SunUpper

/-!
# From local pair transitions to a full weighted layout

The numerical obligations involve the current pair and at most one
successor. They are independent of the occupied positions. A certified
schedule can stop before exhausting the available sequence.
-/

namespace SunRouting
open SunSpacing SunAffine SunMiddle SunTerminal SunFour SunTotals
set_option maxHeartbeats 1400000

structure Route where
  shape : Pattern
  steps : ℕ
  entry : ℕ → SunSpacing.Pair → Region

def Uses (k : ℕ) (x : SunSpacing.Pair) (m : Move) : Prop :=
  m.step.x.i=x.p ∧ m.step.y.i=x.q ∧ Fits k m.step.x ∧ Fits k m.step.y

/-- All quantifiers over positions are bounded by Zone. -/
structure LegalRoute (r : Route) : Prop where
  enough : Enough r.shape
  small : 23 ≤ r.shape.k
  large : r.shape.k ≤ 49
  bottom : (forLength r.shape.k).lo ≤ r.shape.D₀
  tight : r.shape.D₀ ≤ 10
  upper : r.shape.k ≤ (forLength r.shape.k).hi+2*r.shape.s+2
  positive : 1 ≤ r.steps
  length : r.steps ≤ r.shape.s+r.shape.J
  step : ∀ j, j+1 < r.steps → ∀ x y,
    Zone r.shape j x → Zone r.shape (j+1) y → Links r.shape j x y →
    ∃ m : Move, Uses r.shape.k x m ∧ Legal (r.entry j x) m ∧ m.dest=r.entry (j+1) y
  last : ∀ j, j+1 = r.steps → ∀ x, Zone r.shape j x →
    ∃ m : Move, Uses r.shape.k x m ∧ Legal (r.entry j x) m ∧
      m.dest.cap ≤ cutoff r.shape.k r.shape.D₀ ∧ m.dest.high ≤ (r.shape.k-1 : ℕ)

/-- Only the initial pair controls the incoming-region condition. -/
def Entry (r : Route) (S W e C Z : ℕ) : Prop :=
  ∀ x, Zone r.shape 0 x →
    Start (r.entry 0 x) (r.shape.k-1) S (fullMass r.shape.k C)
      (fullSkew r.shape.k Z) W e

def active : List Move → List ℕ
  | [] => []
  | m::ms => m.step.x.i :: m.step.y.i :: active ms

theorem slotSites (f : Endgame) (ms : List Move) :
    (slots f ms).map Slot.site = active ms ++ four f.p f.D := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [slots,List.map_cons,active,List.cons_append,ih]

private theorem routed {r : Route} (ok : LegalRoute r)
    {p D j n : ℕ} {x : SunSpacing.Pair} {xs : List SunSpacing.Pair}
    (ordered : Sequence r.shape j (x::xs)) (length : n ≤ xs.length)
    (left : j+n+1=r.steps) :
    ∃ ms : List Move,
      Valid (r.shape.k-1) (terminal r.shape.k p D r.shape.D₀) (r.entry j x) ms ∧
      Free r.shape.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction n generalizing j x xs with
  | zero =>
    obtain ⟨m,⟨p',q',fit₁,fit₂⟩,legal,cap,endpt⟩ := ok.last j left x ordered.1
    refine ⟨[m],⟨legal,cap,endpt⟩,?_,?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst t
      exact ⟨fit₁,fit₂⟩
    · rw [active,p',q',sites]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | succ n ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      obtain ⟨zone,links,tail⟩ := ordered
      obtain ⟨m,⟨p',q',fit₁,fit₂⟩,legal,dest⟩ :=
        ok.step j (by omega) x y zone tail.1 (links y List.mem_cons_self)
      obtain ⟨ms,valid,free,sub⟩ := ih tail (by simp at length;omega) (by omega)
      refine ⟨m::ms,⟨legal,by rw [dest]; exact valid⟩,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact ⟨fit₁,fit₂⟩
        · exact free _ h
      · rw [active,p',q',sites]
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

theorem obtainLayout {r : Route} (ok : LegalRoute r) {S W e C Z : ℕ}
    (initial : Entry r S W e C Z)
    {paid : List ℕ} (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < r.shape.k)
    (few : paid.length ≤ r.shape.P) : Layout r.shape.k S W e C Z paid := by
  obtain ⟨xs,p,D,len,ordered,lo,hi,room,all⟩ := placement ok.enough nd inBounds few
  have s : Space r.shape.k p D r.shape.D₀ :=
    ⟨ok.small,ok.large,room,ok.bottom,lo,ok.tight,by have h := ok.upper;omega⟩
  have length := ok.length
  have pos := ok.positive
  cases xs with
  | nil => simp at len; omega
  | cons x xs =>
    simp only [List.length_cons] at len
    obtain ⟨ms,valid,free,sub⟩ := routed (p := p) (D := D) ok ordered
      (n := r.steps-1) (by omega) (by omega)
    let f := terminal r.shape.k p D r.shape.D₀
    let flex := (slots f ms).map Slot.site
    have parts : flex.Sublist (sites (x::xs) ++ four p D) := by
      rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
      exact sub.append_right _
    have picked := parts.append_left paid
    have fresh : (paid++flex).Nodup := all.1.sublist picked
    have good : ∀ i ∈ paid++flex, i < r.shape.k :=
      fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
    let us := SunFill.vacant r.shape.k (paid++flex)
    have perm : (paid++us++flex).Perm (List.range r.shape.k) := by
      apply List.Perm.trans (List.perm_append_comm.append_right flex)
      rw [List.append_assoc]
      exact SunFill.complete fresh good
    exact ⟨p,D,r.shape.D₀,us,r.entry 0 x,ms,s,perm,free,initial x ordered.1,valid⟩

/-- One local route for each denominator is enough. -/
def LocalTables (k : ℕ) : Prop :=
  let z := parameters k
  ∀ q : ℕ, 1 ≤ q → q ≤ z.w → ∃ r, r.shape.k=k ∧
    k.primeCounting' ≤ r.shape.P ∧ LegalRoute r ∧
    Entry r (z.slope/q) 1 1 (ownerMass k z.h) (ownerMoment k z.h)

theorem upperFromLocal {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) (localData : LocalTables k) :
    SunExact.BlockAt k := by
  apply SunMiddle.upper lo hi
  intro q ql qu paid nd inBounds few
  obtain ⟨r,eq,num,ok,entry⟩ := localData q ql qu
  subst k
  exact obtainLayout ok entry nd inBounds (few.trans num)

#print axioms SunRouting.obtainLayout
#print axioms SunRouting.upperFromLocal
end SunRouting
