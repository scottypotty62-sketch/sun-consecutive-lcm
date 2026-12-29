import SunBlock
import SunBaseline
import SunMove

/-!
# From an affine schedule to the weighted block of H4

No final coefficients are part of the inputs.  The four virtual positions
use zero as their recorded base, with T and Z added separately. Fixed rows
include the chosen prime owners and any unused free sites at one.
-/

namespace SunMiddle
open SunTotals SunBlock SunAffine SunFour
set_option maxHeartbeats 1000000

def slots (f : Endgame) : List Move → List Slot
  | [] => [⟨f.p,f.F,0⟩,⟨f.p+1,f.F,0⟩,⟨f.p+f.D,f.F,0⟩,⟨f.p+f.D+1,f.F,0⟩]
  | t::ts => ⟨t.step.x.i,t.step.x.F,1⟩ :: ⟨t.step.y.i,t.step.y.F,1⟩ :: slots f ts

def Valid (K : ℕ) (f : Endgame) : Region → List Move → Prop
  | a, [] => a.cap ≤ f.N ∧ a.high ≤ K
  | a, t::ts => Legal a t ∧ Valid K f t.dest ts

def Matches (ss : List Slot) (xs : List Row) : Prop :=
  xs.map Prod.fst = ss.map Slot.site ∧
    ∀ i x, (i,x) ∈ xs → ∃ s ∈ ss, i=s.site ∧ 0 < x ∧ x ∣ s.modulus

private theorem push {ss : List Slot} {xs : List Row} {i x F n : ℕ}
    (h : 0 < x ∧ x ∣ F) (a : Matches ss xs) :
    Matches (⟨i,F,n⟩::ss) ((i,x)::xs) := by
  refine ⟨by simp only [List.map_cons,a.1],?_⟩
  intro j y hj
  rcases List.mem_cons.mp hj with e | g
  · cases e
    exact ⟨_,List.mem_cons_self,rfl,h⟩
  · obtain ⟨s,hs,w⟩ := a.2 _ _ g
    exact ⟨s,List.mem_cons_of_mem _ hs,w⟩

theorem construct {K R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (ok : Ready f K) (table : Local f)
    (plan : Valid K f a ts) (s : Inside a R B) :
    ∃ xs : List Row, Matches (slots f ts) xs ∧
      mass xs = mass (base (slots f ts)) + f.T + R ∧
      moment xs = moment (base (slots f ts)) + f.Z + B := by
  induction ts generalizing a R B with
  | nil =>
    obtain ⟨hn,hk⟩ := plan
    have hB : B ≤ K*R := by
      have top := s.2.2.2.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg R))
      exact_mod_cast top
    obtain ⟨u,x,v,y,hu,hx,hv,hy,me,mo⟩ := correctLocal ok table (s.2.1.trans hn) hB
    refine ⟨[(f.p,u),(f.p+1,x),(f.p+f.D,v),(f.p+f.D+1,y)],?_,?_,?_⟩
    · exact push hu (push hx (push hv (push hy ⟨rfl,by simp⟩)))
    · simp only [slots,base,mass]
      omega
    · simp only [slots,base,moment,Nat.mul_zero]
      omega
  | cons t ts ih =>
    obtain ⟨h,next⟩ := plan
    obtain ⟨x,y,r,b,dx,dy,em,ez,inside⟩ := advance h s
    obtain ⟨ys,fit,me,mo⟩ := ih next inside
    refine ⟨(t.step.x.i,x)::(t.step.y.i,y)::ys,push dx (push dy fit),?_,?_⟩
    · simp only [slots,base,mass]
      omega
    · simp only [slots,base,moment,Nat.mul_one]
      omega

private theorem totals (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

/-- Conditional H4 block for the intermediate lengths. All hypotheses
refer only to the layout, initial state, divisibility tables and schedule. -/
theorem build {k n r G R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (fixed : List Row) (hr : 0 < r)
    (ok : Ready f (k-1)) (table : Local f)
    (plan : Valid (k-1) f a ts) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (slots f ts).map Slot.site).Perm (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (flex : ∀ s ∈ slots f ts, ∀ i : Fin k, i.val=s.site →
      s.modulus ∣ Nat.lcm G (cap i))
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (slots f ts)) + f.T + R ≤ (k-1).factorial)
    (target : (mass fixed + mass (base (slots f ts)) + f.T + R) * r +
      (moment fixed + moment (base (slots f ts)) + f.Z + B) = n) :
    Block k n G := by
  obtain ⟨xs,fit,me,mo⟩ := construct ok table plan initial
  have p : ((fixed++xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,fit.1]
    exact perm
  have apart := (List.nodup_append.mp (perm.nodup_iff.mpr List.nodup_range)).2.2
  obtain ⟨c,mem,pin,hm,hb⟩ := SunLayout.vector p
  rw [(totals fixed xs).1,me,← Nat.add_assoc,← Nat.add_assoc] at hm
  rw [(totals fixed xs).2,mo,← Nat.add_assoc,← Nat.add_assoc] at hb
  refine ⟨r,hr,c,?_,?_,hm.trans_le small,by rw [hm,hb,target]⟩
  · intro i
    rcases List.mem_append.mp (mem i) with h | h
    · obtain ⟨pos,dvd⟩ := already i _ h
      exact ⟨pos,Or.inl dvd⟩
    · obtain ⟨u,hu,eq,pos,dvd⟩ := fit.2 _ _ h
      refine ⟨pos,Or.inr (Or.inl ⟨dvd_trans dvd (flex u hu i eq),?_⟩)⟩
      intro z hz zk
      obtain ⟨j,hj,x,hx,_⟩ := guarded z hz zk
      refine ⟨j,?_,hj i⟩
      intro e
      apply apart j.val (List.mem_map.mpr ⟨(j.val,x),hx,rfl⟩)
        u.site (List.mem_map.mpr ⟨u,hu,rfl⟩)
      exact (congrArg Fin.val e).trans eq
  · intro z hz zk
    obtain ⟨j,hj,x,hx,dvd⟩ := guarded z hz zk
    refine ⟨j,hj,?_⟩
    rw [pin j x (List.mem_append_left _ hx)]
    exact dvd

#print axioms SunMiddle.construct
#print axioms SunMiddle.build
end SunMiddle
