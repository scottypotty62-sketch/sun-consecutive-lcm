import ThirteenRows

/-!
# Soundness of the high coefficient computation

No completeness assumption is made on any list of choices. A bit can only
be present if there is a sequence of legal coefficients giving its mass and
moment. The pitch prevents a moment from spilling into the next row below
the requested mass threshold.
-/

namespace SunThirteen

inductive Coeffs (p r : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil (i : Nat) : Coeffs p r i 0 0 0
  | cons {i c n s w : Nat} :
    legal p r i c = true → Coeffs p r (i+1) n s w → Coeffs p r i (n+1) (c+s) (i*c+w)

theorem subword {x y i : Nat} (h : x &&& y = x) (p : x.testBit i = true) :
    y.testBit i = true := by
  have he := congrArg (fun n : Nat => n.testBit i) h
  simpa only [Nat.testBit_and, p, Bool.true_and] using he

theorem spread_bit {stride bits j : Nat} {l : List Nat}
    (h : (spread stride bits l).testBit j = true) :
    ∃ x ∈ l, x*stride ≤ j ∧ bits.testBit (j - x*stride) = true := by
  induction l with
  | nil => simp [spread] at h
  | cons x xs ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hx | hx
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨t, ht, he⟩ := ih hx
      exact ⟨t, List.mem_cons_of_mem x ht, he⟩

theorem decode {p r scale i clip pitch low code : Nat} {slots : List Slot}
    (len : i + slots.length = 13)
    (hg : gridOK p r scale i slots = true)
    (hf : (profile p r i slots low).ok = true)
    (hc : (pack clip (pitch+i) slots).testBit code = true) :
    ∃ h y : Nat, y ≤ 12*h ∧ code = pitch*h + y ∧
      Coeffs p r i slots.length ((profile p r i slots low).s + scale*h)
        ((profile p r i slots low).w + scale*y) := by
  induction slots generalizing i low code with
  | nil =>
    simp only [pack, Nat.testBit_one_eq_true_iff_self_eq_zero] at hc
    exact ⟨0, 0, Nat.le_refl _, hc, Coeffs.nil i⟩
  | cons u us ih =>
    simp only [List.length_cons] at len
    have hl : i + 1 + us.length = 13 := by omega
    simp only [gridOK, Bool.and_eq_true, List.all_eq_true] at hg
    by_cases e : u.choices.isEmpty = true
    · simp only [pack, e, if_true] at hc
      simp only [profile, e, if_true, put, Bool.and_eq_true] at hf
      obtain ⟨h, y, hy, he, proof⟩ := ih hl hg.2 hf.2 hc
      refine ⟨h, y, hy, he, ?_⟩
      simpa only [List.length_cons, profile, e, if_true, put, Nat.add_assoc] using
        Coeffs.cons hf.1 proof
    · simp only [pack, if_neg e, Nat.testBit_and, Bool.and_eq_true] at hc
      simp only [profile, if_neg e, put, Bool.true_and] at hf
      obtain ⟨x, hx, le, bit⟩ := spread_bit hc.2
      obtain ⟨h, y, hy, he, proof⟩ := ih hl hg.2 hf bit
      refine ⟨x+h, i*x+y, ?_, ?_, ?_⟩
      · have := Nat.mul_le_mul_right x (show i ≤ 12 by omega)
        omega
      · calc
          code = x*(pitch+i) + (code - x*(pitch+i)) := (Nat.add_sub_of_le le).symm
          _ = pitch*(x+h) + (i*x+y) := by
            rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_comm x pitch, Nat.mul_comm x i]
            omega
      · simpa only [List.length_cons, profile, if_neg e, put, Nat.mul_add,
          Nat.mul_left_comm i scale, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Coeffs.cons (hg.1 x hx) proof

theorem required_bit {l : List Slice} {c : Slice} {pitch y : Nat}
    (hm : c ∈ l) (hb : c.bits.testBit y = true) :
    (required pitch l).testBit (pitch*c.h + y) = true := by
  induction l with
  | nil => simp at hm
  | cons v vs ih =>
    simp only [required, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with rfl | h
    · exact Or.inl (by simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.le_add_right, Nat.add_sub_cancel_left, true_and] using hb)
    · exact Or.inr (ih h)

theorem below {pitch bits y : Nat} (h : bits >>> pitch = 0)
    (p : bits.testBit y = true) : y < pitch := by
  apply Nat.lt_of_not_ge
  intro he
  have eq := congrArg (fun n : Nat => n.testBit (y-pitch)) h
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le he, p, Nat.zero_testBit] at eq
  contradiction

theorem unique {u v y : Nat} {g : Grid} {c : Slice}
    (hc : c.h ≤ g.n) (hy : y < g.pitch)
    (b : v ≤ 12*u) (e : g.pitch*c.h + y = g.pitch*u + v) :
    u = c.h ∧ v = y := by
  have eq : u = c.h := by
    rcases Nat.lt_trichotomy u c.h with h | h | h
    · have a := Nat.mul_le_mul_left g.pitch (show u+1 ≤ c.h from h)
      rw [Nat.mul_succ] at a
      unfold Grid.pitch at *
      omega
    · exact h
    · have a := Nat.mul_le_mul_left g.pitch (show c.h+1 ≤ u from h)
      rw [Nat.mul_succ] at a
      omega
  subst u
  exact ⟨rfl, Nat.add_left_cancel e.symm⟩

theorem source_ok {v : Ref} {low y : Nat}
    (f : (profile v.g.p v.g.r 0 v.g.slots low).ok = true)
    (b : v.cell.bits.testBit y = true) :
    Coeffs v.g.p v.g.r 0 13 ((profile v.g.p v.g.r 0 v.g.slots low).s + v.g.scale*v.cell.h)
      ((profile v.g.p v.g.r 0 v.g.slots low).w + v.g.scale*y) := by
  have ok := v.ok
  simp only [Grid.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at ok
  have m : v.cell ∈ v.g.slices := List.getElem_mem v.bound
  obtain ⟨h, clip⟩ := ok.1.2 _ m
  have bound := below clip b
  have len := ok.1.1.1.2
  have bp := subword ok.2 (required_bit m b)
  obtain ⟨u, w, bu, eq, proof⟩ :=
    decode (pitch := v.g.pitch) (by simpa using len) ok.1.1.2 f bp
  obtain ⟨eu, ew⟩ := unique h bound bu eq
  rwa [eu, ew, len] at proof

#print axioms SunThirteen.source_ok
end SunThirteen
