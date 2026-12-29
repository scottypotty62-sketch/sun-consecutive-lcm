import TailRun

/-!
# Validity of the complete variable layout

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The placement need only supply sites for the maximum number of
steps. Unused sites will be filled with ones at the end.
-/

namespace SunTail
open Finset SunLong SunSchedule SunTotals SunDigits
set_option maxHeartbeats 700000

variable {k r G s g J z A P T : ℕ}
variable {bs : List ℕ} {ds : List Digit} {D : ℕ → ℕ} {F : Finset ℕ}

theorem assemble (G z j : ℕ) (ds : List Digit) (ms : List Pair) :
    layout G z j ds ms = ordinary ms ++ digitsAt G z j 1 ds := by
  induction ms with
  | nil => rfl
  | cons b bs ih => simp only [layout,ordinary,ih,List.cons_append]

structure Certificate (k r G z A T : ℕ) (fixed : List Row) where
  ds : List Digit
  j : ℕ
  ms : List Pair
  ready : Ready k G z j 1 ds
  period : T = width ds * z
  valid : Valid k T ⟨A,(k:ℚ)/2,(k:ℚ)/20⟩ ms
  fresh : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Nodup
  bound : ∀ i ∈ fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site, i < k
  flex : ∀ x ∈ layout G z j ds ms, ∀ i : Fin k, i.val=x.site →
    x.modulus ∣ SunBlock.available r i

theorem Placement.certify (p : Placement k s g J r G z F D bs)
    (fixed : List Row) (unique : (fixed.map Prod.fst).Nodup)
    (bound : ∀ v ∈ fixed, v.1 < k) (eq : (fixed.map Prod.fst).toFinset=F)
    (sp : 0 < s) (jp : 0 < J) (cm : Common k r G F)
    (path : Scalar k G (bs.prod*z) s g J D 0 A) :
    Nonempty (Certificate k r G z A (bs.prod*z) fixed) := by
  obtain ⟨w⟩ := path.run jp cm p (Nat.zero_le _)
  have ordinary_free (t : ℕ) (mem : t ∈ (ordinary w.ms).map Slot.site) :
      t < k ∧ t ∉ F ∧ t ∉ (digitsAt G z p.j 1 p.ds).map Slot.site := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,_,hi,a,_⟩ := w.site x hx
    obtain ⟨pn,qn⟩ := p.board.order n hi.le
    rcases a with h|h
    · rw [h]
      obtain ⟨f,v,_⟩ := p.low n hi
      exact ⟨pn.trans qn,f,v⟩
    · rw [h]
      obtain ⟨f,v,_⟩ := p.high n hi
      exact ⟨qn,f,v⟩
  have usable (i : ℕ) (mem : i ∈ (layout G z p.j p.ds w.ms).map Slot.site) :
      i < k ∧ i ∉ F := by
    rw [assemble,List.map_append,List.mem_append] at mem
    rcases mem with a|a
    · obtain ⟨x,y,_⟩ := ordinary_free i a
      exact ⟨x,y⟩
    · exact p.fixed _ a
  refine ⟨⟨p.ds,p.j,w.ms,p.ready,by rw [p.size],?_,?_,?_,?_⟩⟩
  · rw [← p.board.stage_first sp A]
    exact w.valid
  · refine List.nodup_append.mpr ⟨unique,?_,?_⟩
    · rw [assemble,List.map_append]
      refine List.nodup_append.mpr ⟨w.unique,p.distinct,?_⟩
      intro i hi j hj e
      subst j
      exact (ordinary_free _ hi).2.2 hj
    · intro i hi j hj e
      subst j
      exact (usable _ hj).2 (eq ▸ List.mem_toFinset.mpr hi)
  · intro i mem
    rcases List.mem_append.mp mem with a|a
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      exact bound x hx
    · exact (usable _ a).1
  · intro x hx i e
    rw [assemble,List.mem_append] at hx
    rcases hx with a|a
    · obtain ⟨_,_,_,_,b⟩ := w.site x a
      rw [b,← e,avail_eq]
    · rw [digits_common x a]
      exact cm i (e.symm ▸ (p.fixed x.site (List.mem_map.mpr ⟨x,a,rfl⟩)).2)

#print axioms SunTail.Placement.certify
end SunTail
