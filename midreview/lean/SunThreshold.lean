import SunRun
import SunCriterion

/-!
# Initial schedule checks at each denominator

At the lower lengths the prescribed scale and the start test (A)
determine the interval. At the upper lengths the owner budgets are
already known as functions of the length, so each denominator admits
a direct test before the row checks.
-/

namespace SunGeo
open SunSpacing SunAffine SunRouting SunMiddle
set_option maxHeartbeats 1800000

def lowerTest (k m S : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(SunCriterion.lam k m : ℚ)*S/100 ∧
    h.trim=(SunCriterion.twiceQ k m : ℚ)/200

instance (k m S : ℕ) (h : Head) : Decidable (lowerTest k m S h) := by
  unfold lowerTest
  infer_instance

theorem lower {k m S P : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : lowerTest k m S (head z xs)) :
    SunCriterion.Local k m S P := by
  subst k
  refine ⟨route z xs,rfl,hc,legal cert ok,?_⟩
  intro x _
  obtain ⟨c,v,t⟩ := start
  change frame (head z xs) ⟨0,z.k-1⟩ = SunCriterion.region z.k m S
  dsimp [frame,w,SunCriterion.region]
  simp only [c,v,t,zero_add,sub_zero]
  ring_nf

def upperTest (K S C Z : ℕ) (h : Head) : Prop :=
  C ≤ S ∧ h.minimum ≤ (S : ℚ)-C ∧ S ≤ h.cap ∧
  0 ≤ h.trim*K ∧ 2*(h.trim*K) ≤ K ∧
  ((S+Z : ℕ) : ℚ) ≤ (K-2*(h.trim*K))*((S : ℚ)-C)

instance (K S C Z : ℕ) (h : Head) : Decidable (upperTest K S C Z h) := by
  unfold upperTest
  infer_instance

def meets (k m : ℕ) (h : Head) : Prop :=
  let f := parameters k
  upperTest (k-1) (f.slope/m) (fullMass k (ownerMass k f.h))
    (fullSkew k (ownerMoment k f.h)) h

instance (k m : ℕ) (h : Head) : Decidable (meets k m h) := by
  unfold meets
  infer_instance

theorem startUpper {K S C Z : ℕ} {h : Head} (e : upperTest K S C Z h) :
    Start (frame h ⟨0,K⟩) K S C Z 1 1 := by
  obtain ⟨cost,v,c,lo,mid,weight⟩ := e
  refine ⟨by decide,cost,v,c,?_,?_,?_,?_,?_⟩
  · simpa [frame,w] using lo
  · simpa [frame,w] using mid
  · simp only [frame,w,Nat.cast_zero,sub_zero]
    linarith only [mid]
  · simpa only [frame,w,Nat.cast_zero,sub_zero,zero_add,one_mul,Nat.cast_one] using weight
  · simp only [frame,w,Nat.cast_zero,sub_zero,one_mul,Nat.cast_one]
    linarith only [weight]

def Single (k m : ℕ) : Prop :=
  let f := parameters k
  ∃ r, r.shape.k=k ∧ k.primeCounting' ≤ r.shape.P ∧ LegalRoute r ∧
    Entry r (f.slope/m) 1 1 (ownerMass k f.h) (ownerMoment k f.h)

theorem single {k m : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (hk : z.k=k) (hc : k.primeCounting' ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : meets k m (head z xs)) :
    Single k m := by
  subst k
  exact ⟨route z xs,rfl,hc,legal cert ok,fun _ _ => startUpper start⟩

theorem upper {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49)
    (cases : ∀ m, 1 ≤ m → m ≤ (parameters k).w → Single k m) : SunExact.BlockAt k :=
  upperFromLocal lo hi cases

#print axioms lower
#print axioms single
#print axioms upper
end SunGeo
