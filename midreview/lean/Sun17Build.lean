import Sun17Weak

/-!
# A length-17 block with one restricted interior site

Only the slot at a multiple of 13 uses the smaller common modulus.
The other prime maxima are covered by the fixed assignments.
-/

namespace SunShift17
open SunMiddle SunRelax SunTotals SunBlock SunAffine SunFour
set_option maxHeartbeats 1700000

def modulus (k r i : ℕ) :=
  Nat.lcm (if 13 ∣ r+i then SunExact.G k / 13 else SunExact.G k)
    (i.factorial * (k-1-i).factorial)

def Fit (k r : ℕ) (s : Site) : Prop :=
  s.F ∣ modulus k r s.i

def FreeAt (k r : ℕ) (ts : List Move) : Prop :=
  ∀ t ∈ ts, Fit k r t.step.x ∧ Fit k r t.step.y

private theorem totals (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

/-- Conditional H4 block for the intermediate lengths. All hypotheses
refer only to the layout, initial state, divisibility tables and schedule. -/
theorem build17 {k n r R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (fixed : List Row) (hr : 0 < r) (avoid : Sun17Criterion.Safe r)
    (ok : Ready f (k-1)) (table : Local f)
    (plan : Valid (k-1) f a ts) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (slots f ts).map Slot.site).Perm (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (flex : ∀ s ∈ slots f ts, s.modulus ∣ modulus k r s.site)
    (guarded : Protected17 k r fixed)
    (small : mass fixed + mass (base (slots f ts)) + f.T + R ≤ (k-1).factorial)
    (target : (mass fixed + mass (base (slots f ts)) + f.T + R) * r +
      (moment fixed + moment (base (slots f ts)) + f.Z + B) = n) :
    Flex17 k n (SunExact.G k) := by
  obtain ⟨xs,fit,me,mo⟩ := construct ok table plan initial
  have p : ((fixed++xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,fit.1]
    exact perm
  have apart := (List.nodup_append.mp (perm.nodup_iff.mpr List.nodup_range)).2.2
  obtain ⟨c,mem,pin,hm,hb⟩ := SunLayout.vector p
  rw [(totals fixed xs).1,me,← Nat.add_assoc,← Nat.add_assoc] at hm
  rw [(totals fixed xs).2,mo,← Nat.add_assoc,← Nat.add_assoc] at hb
  refine ⟨r,hr,avoid,c,?_,?_,hm.trans_le small,by rw [hm,hb,target]⟩
  · intro i
    rcases List.mem_append.mp (mem i) with h | h
    · obtain ⟨pos,dvd⟩ := already i _ h
      exact ⟨pos,Or.inl dvd⟩
    · obtain ⟨u,hu,eq,pos,dvd⟩ := fit.2 _ _ h
      have div := flex u hu
      rw [← eq] at div
      refine ⟨pos,Or.inr (Or.inl ⟨dvd_trans dvd div,?_⟩)⟩
      intro z hz zk zn
      obtain ⟨j,hj,x,hx,_⟩ := guarded z hz zk zn
      refine ⟨j,?_,hj i⟩
      intro e
      apply apart j.val (List.mem_map.mpr ⟨(j.val,x),hx,rfl⟩)
        u.site (List.mem_map.mpr ⟨u,hu,rfl⟩)
      exact (congrArg Fin.val e).trans eq
  · intro z hz zk zn
    obtain ⟨j,hj,x,hx,dvd⟩ := guarded z hz zk zn
    refine ⟨j,hj,?_⟩
    rw [pin j x (List.mem_append_left _ hx)]
    exact dvd

#print axioms SunMiddle.construct
#print axioms build17
end SunShift17
