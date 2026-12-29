import SunOne

/-!
# Iterating the verified row checks

The route references only consecutive rows of the schedule. A single
integer test at the end uses the certified four-site capacity. In
particular there is no case split over the sets of occupied sites.
-/

namespace SunGeo
open SunSpacing SunAffine SunRouting SunTerminal
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def head (z : Pattern) : List Row → Head
  | [] => ⟨cutoff z.k z.D₀,0,0⟩
  | r::_ => r.h

def sweep (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head z rs) && sweep z p (j+1) rs

def bounds (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧ z.D₀+2*z.s+2*z.P+2 ≤ z.k ∧
  2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1 ∧ 23 ≤ z.k ∧ z.k ≤ 49 ∧
  (forLength z.k).lo ≤ z.D₀ ∧ z.D₀ ≤ 10 ∧ z.k ≤ (forLength z.k).hi+2*z.s+2 ∧
  z.s < n ∧ n ≤ z.s+z.J

instance (z : Pattern) (n : ℕ) : Decidable (bounds z n) := by
  unfold bounds
  infer_instance

def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (bounds z xs.length) && sweep z p 0 xs

def route (z : Pattern) (xs : List Row) : Route :=
  ⟨z,xs.length,fun j x => incoming z j (head z (xs.drop j)) x⟩

private theorem locate {z : Pattern} {p : SunProfile.Grid} {a j : ℕ} {xs : List Row}
    (ok : sweep z p a xs = true) (hj : j < xs.length) :
    ∃ r, head z (xs.drop j)=r.h ∧ rowTest z p (a+j) r (head z (xs.drop (j+1))) = true := by
  induction j generalizing a xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons r rs =>
      rw [sweep] at ok
      exact ⟨r,rfl,(Bool.and_eq_true_iff.mp ok).1⟩
  | succ j ih =>
    cases xs with
    | nil => contradiction
    | cons r rs =>
      rw [sweep] at ok
      obtain ⟨v,eq,h⟩ := ih (Bool.and_eq_true_iff.mp ok).2 (by simp at hj;omega)
      rw [show a+1+j=a+(j+1) by omega] at h
      exact ⟨v,eq,h⟩

theorem legal {z : Pattern} {p : SunProfile.Grid} {xs : List Row}
    (cert : SunProfile.Field z.k p) (ok : test z p xs = true) :
    LegalRoute (route z xs) := by
  unfold test at ok
  obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,g,d,space,nested,lo,hi,start,stop,limit,more,length⟩ := of_decide_eq_true b
  refine ⟨⟨g,d,space,nested⟩,lo,hi,start,stop,limit,?_,length,?_,?_⟩
  · exact s.trans more.le
  · intro j hj x y hx hy link
    change j+1 < xs.length at hj
    obtain ⟨r,hr,w⟩ := locate e (by omega : j < xs.length)
    rw [zero_add] at w
    refine ⟨make z.k x y r (head z (xs.drop (j+1))),uses,?_,?_⟩
    · change Legal (incoming z j (head z (xs.drop j)) x) _
      rw [hr]
      exact row cert s hx (follow hy link) w
    · dsimp [route,incoming]
      rfl
  · intro j hj x hx
    change j+1 = xs.length at hj
    obtain ⟨r,hr,w⟩ := locate e (by omega : j < xs.length)
    rw [zero_add,hj,List.drop_length] at w
    refine ⟨make z.k x x r (head z []),uses,?_,le_rfl,?_⟩
    · change Legal (incoming z j (head z (xs.drop j)) x) _
      rw [hr]
      exact row cert s hx (endStep hx (by omega)) w
    · change (frame (head z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head,frame,zero_mul,sub_zero]
      change Zone z j x at hx
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)

#print axioms legal
end SunGeo
