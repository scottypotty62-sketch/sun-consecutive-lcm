import ThirteenDecode

/-!
# Soundness of the periodic masks

A channel encodes a subset of the progression classes hit directly. A second
channel, read backwards, supplies their additive inverses. Reflection of a
weighted block is justified separately, at the interface with SunRows.
-/
namespace SunThirteen

def Covered (v : Nat) : Prop :=
  ∃ p r s w : Nat, r < p ∧ Coeffs p r 0 13 s w ∧ s ≤ 479001600 ∧
    81259200 % (s*p) = 0 ∧ (7*v) % (s*p) = (s*r+w) % (s*p)

theorem transport {i j step : Nat} (eq : i%step = j%step) (a : Nat) :
    (7*(a+18*i))%(18*step) = (7*(a+18*j))%(18*step) := by
  have e : (18*i)%(18*step) = (18*j)%(18*step) := by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, eq]
  rw [Nat.mul_mod, Nat.add_mod, e, ← Nat.add_mod, ← Nat.mul_mod]

theorem shift_ok {a step base y j : Nat} {v : Shift}
    (val : v.valid a step base = true)
    (bit : v.src.bits.testBit y = true)
    (align : j%step = (base+(v.off+y))%step) :
    Covered (a+18*j) := by
  have ok := v.src.ref.ok
  simp only [Grid.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [Shift.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at val
  obtain ⟨t, bt, et⟩ := dilate_ok ok.1.1.1.1.2 (subword v.src.ok bit)
  let g := v.src.ref.g
  let f := profile g.p g.r 0 g.slots v.low
  let s := f.s + g.scale*v.src.ref.cell.h
  refine ⟨g.p,g.r,s,f.w+g.scale*t, ok.1.1.1.1.1, source_ok val.1.1.1.1 bt,
    val.1.1.1.2, val.1.2, ?_⟩
  have e : (7*(a + 18*(base+v.off)))%(s*g.p) = (s*g.r+f.w)%(s*g.p) := val.2
  have per : s*g.p = 18*step := val.1.1.2
  have shift : 7*(a + 18*(base+(v.off+y))) = 7*(a + 18*(base+v.off)) + g.scale*t := by
    rw [Grid.scale, Nat.mul_assoc]
    change y = g.f*t at et
    omega
  rw [per, transport align a, ← per, shift, ← Nat.add_assoc (s*g.r),
    Nat.add_mod, e, ← Nat.add_mod]

theorem stamps_ok {a step base i j : Nat} {l : List Shift}
    (val : ∀ v ∈ l, v.valid a step base = true)
    (h : (stamps l).testBit i = true)
    (eq : j%step = (base+i)%step) : Covered (a + 18*j) := by
  induction l with
  | nil => simp [stamps] at h
  | cons v vs ih =>
    simp only [stamps, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨le, bit⟩ | h
    · exact shift_ok (val v List.mem_cons_self) bit (by rwa [Nat.add_sub_of_le le])
    · exact ih (fun t ht => val t (List.mem_cons_of_mem v ht)) h

theorem layers_ok {a step i j : Nat} {l : List Region}
    (val : ∀ u ∈ l, u.valid a step = true)
    (h : (layers l).testBit i = true)
    (eq : j%step = i%step) : Covered (a + 18*j) := by
  induction l with
  | nil => simp [layers] at h
  | cons u us ih =>
    simp only [layers, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨le, bit⟩ | h
    · have hv := val u List.mem_cons_self
      simp only [Region.valid, List.all_eq_true] at hv
      exact stamps_ok hv bit (by rwa [Nat.add_sub_of_le le])
    · exact ih (fun t ht => val t (List.mem_cons_of_mem u ht)) h

theorem tile_bit {step w n i : Nat} (h : (tile step w n).testBit i = true) :
    ∃ j, w.testBit j = true ∧ i%step = j%step := by
  induction n generalizing i with
  | zero => simp [tile] at h
  | succ n ih =>
    simp only [tile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with b | ⟨le,b⟩
    · exact ⟨i,b,rfl⟩
    · obtain ⟨j,bj,eq⟩ := ih b
      refine ⟨j,bj,?_⟩
      calc
        i%step = (step+(i-step))%step := by rw [Nat.add_sub_of_le le]
        _ = j%step := by rw [Nat.add_mod_left, eq]

theorem channel_ok {a j : Nat} {l : List Batch} (val : valid a l = true)
    (h : (channel l).testBit j = true) : Covered (a + 18*j) := by
  simp only [valid, List.all_eq_true] at val
  induction l with
  | nil => simp [channel] at h
  | cons b bs ih =>
    simp only [channel, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hb | hb
    · simp only [Batch.word] at hb
      obtain ⟨i,hi,eq⟩ := tile_bit hb
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
        Bool.and_eq_true, Bool.or_eq_true] at hi
      rcases hi.2 with h | h
      · exact layers_ok (val _ List.mem_cons_self) h eq
      · exact layers_ok (val _ List.mem_cons_self) h (by rwa [Nat.add_mod_left])
    · exact ih hb (fun t ht => val t (List.mem_cons_of_mem b ht))

theorem mask_bit {n j : Nat} (hj : j < n) :
    ((1 <<< n)-1 : Nat).testBit j = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem mirror_bit {a j w : Nat} (ha : a < 18) (hj : j < 4514400)
    (h : (mirrored a w).testBit j = true) :
    ∃ k, w.testBit k = true ∧ a+18*j+(opposite a+18*k) = 81259200 := by
  have size : (1 <<< 23 : Nat) = 8388608 := by decide +kernel
  by_cases e : a = 0
  · simp only [mirrored, if_pos e, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have bit := reverse_ok (by rw [size]; omega) h.2
    refine ⟨_,bit,?_⟩
    unfold opposite
    omega
  · simp only [mirrored, if_neg e, Nat.testBit_shiftRight] at h
    have bit := reverse_ok (by rw [size]; omega) h
    refine ⟨_,bit,?_⟩
    unfold opposite
    omega

def Either (v : Nat) : Prop := Covered v ∨ ∃ u, Covered u ∧ v+u = 81259200

theorem check_ok {a j : Nat} {l z : List Batch} (ha : a < 18) (hj : j < 4514400)
    (vl : valid a l = true) (vz : valid (opposite a) z = true)
    (h : check a l z = true) : Either (a+18*j) := by
  simp only [check, beq_iff_eq] at h
  have bit := subword h (mask_bit hj)
  simp only [Nat.testBit_or, Bool.or_eq_true] at bit
  rcases bit with b | b
  · exact Or.inl (channel_ok vl b)
  · obtain ⟨k,bk,eq⟩ := mirror_bit ha hj b
    exact Or.inr ⟨_,channel_ok vz bk,eq⟩

def Complete : Prop :=
  ∀ a : Nat, a < 18 → ∃ l z : List Batch, valid a l = true ∧
    valid (opposite a) z = true ∧ check a l z = true

theorem complete_ok (all : Complete) (v : Nat) (hv : v < 81259200) : Either v := by
  have ha := Nat.mod_lt v (show 0 < 18 by decide)
  obtain ⟨l,z,vl,vz,h⟩ := all _ ha
  have e := check_ok ha (show v/18 < 4514400 by omega) vl vz h
  rwa [Nat.mod_add_div] at e

#print axioms SunThirteen.complete_ok
end SunThirteen
