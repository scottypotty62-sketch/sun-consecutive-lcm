import TwelveDecode

/-!
# Soundness of the residue-channel assembly

Every stored shift is checked at its origin modulo its own progression
period. A set bit y advances the first moment by 126 y, exactly the same
amount by which the desired z advances. Grouping shifts into regions is
a memory optimization. The checker allows a single wrap at the top.
-/

namespace SunTwelve

def Covered (v : Nat) : Prop :=
  ∃ r s w : Nat, r < 120 ∧ Coeffs r 0 12 s w ∧ s ≤ 39916800 ∧
    19800000 % (s*120) = 0 ∧ (7*v) % (s*120) = (s*r+w) % (s*120)

theorem shift_ok {a base y : Nat} {v : Shift}
    (val : v.valid a base = true)
    (bit : v.src.cell.bits.testBit y = true) :
    Covered (a + 18*(base+(v.off+y))) := by
  have ok := v.src.ok
  simp only [Grid.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [Shift.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at val
  let r := v.src.g.r
  let f := profile r 0 v.src.g.slots v.low
  let s := f.s + 126*v.src.cell.h
  refine ⟨r, s, f.w+126*y, ok.1.1.1.1, source_ok val.1.1.1 bit, val.1.1.2, val.1.2, ?_⟩
  have e : (7*(a + 18*(base+v.off))) % (s*120) = (s*r+f.w) % (s*120) := val.2
  rw [show 7*(a + 18*(base+(v.off+y))) = 7*(a + 18*(base+v.off)) + 126*y by omega,
      ← Nat.add_assoc (s*r), Nat.add_mod, e, ← Nat.add_mod]

theorem stamps_ok {a base j : Nat} {l : List Shift}
    (val : ∀ v ∈ l, v.valid a base = true)
    (h : (stamps l).testBit j = true) : Covered (a + 18*(base+j)) := by
  induction l with
  | nil => simp [stamps] at h
  | cons v vs ih =>
    simp only [stamps, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨le, bit⟩ | h
    · have e := shift_ok (val v List.mem_cons_self) bit
      rwa [Nat.add_sub_of_le le] at e
    · exact ih (fun t ht => val t (List.mem_cons_of_mem v ht)) h

theorem channels_ok {a j : Nat} {l : List Region}
    (val : ∀ u ∈ l, u.valid a = true)
    (h : (channels l).testBit j = true) : Covered (a + 18*j) := by
  induction l with
  | nil => simp [channels] at h
  | cons u us ih =>
    simp only [channels, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨le, bit⟩ | h
    · have hv := val u List.mem_cons_self
      simp only [Region.valid, List.all_eq_true] at hv
      have e := stamps_ok hv bit
      rwa [Nat.add_sub_of_le le] at e
    · exact ih (fun t ht => val t (List.mem_cons_of_mem u ht)) h

theorem mask_bit {n j : Nat} (hj : j < n) :
    ((1 <<< n)-1 : Nat).testBit j = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem check_ok {a j : Nat} {l : List Region} (h : check a l = true) (hj : j < 1100000) :
    Covered (a + 18*j) ∨ Covered (a + 18*(1100000+j)) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have e := subword h.2 (mask_bit hj)
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at e
  exact e.imp (channels_ok h.1) (channels_ok h.1)

def Complete : Prop := ∀ a : Nat, a < 18 → ∃ l : List Region, check a l = true

theorem complete_ok (all : Complete) (v : Nat) (hv : v < 19800000) :
    Covered v ∨ Covered (19800000 + v) := by
  obtain ⟨l, hl⟩ := all (v%18) (Nat.mod_lt _ (by decide))
  have e := check_ok hl (show v/18 < 1100000 by omega)
  rwa [Nat.mod_add_div, show v%18 + 18*(1100000 + v/18) = 19800000 + v by omega] at e

#print axioms SunTwelve.complete_ok
end SunTwelve
