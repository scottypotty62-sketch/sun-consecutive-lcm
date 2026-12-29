module
public import SieveWires

/-!
# Extracting menu choices from checked packed sums

For a fixed field, the mux descends one path through the binary menu
tree. Missing leaves denote a zero increment. All actual coefficients
at zero increment are checked as part of the row baseline.
-/

@[expose] public section

namespace SunSixteen

theorem leftover {u x : Nat} {cs xs : List Nat} (h : x ∈ (mux u cs xs).2) :
    x ∈ xs := by
  induction cs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact h
    | cons y ys => exact List.mem_cons_of_mem y h
  | cons c cs ih =>
    rw [mux] at h
    exact ih (ih h)

theorem mux_digit {n j : Nat} (hj : j < n) {xs cs : List Nat}
    (values : ∀ x ∈ xs, x < 4096)
    (selectors : ∀ c ∈ cs, digit c j = 0 ∨ digit c j = 1048575) :
    digit (mux (unitMask n) cs xs).1 j = 0 ∨ digit (mux (unitMask n) cs xs).1 j ∈ xs := by
  induction cs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Or.inl (digit_zero _)
    | cons x xs =>
      right
      rw [mux]
      change digit (x * unitMask n) j ∈ x :: xs
      have hx := values x (List.mem_cons_self ..)
      rw [digit_const hj (by omega : x < 1048576)]
      exact List.mem_cons_self ..
  | cons c cs ih =>
    let a := mux (unitMask n) cs xs
    let b := mux (unitMask n) cs a.2
    have rest (d : Nat) (hd : d ∈ cs) : digit d j = 0 ∨ digit d j = 1048575 :=
      selectors _ (List.mem_cons_of_mem c hd)
    have left : digit a.1 j = 0 ∨ digit a.1 j ∈ xs := ih values rest
    have right : digit b.1 j = 0 ∨ digit b.1 j ∈ a.2 :=
      ih (fun x hx => values x (leftover hx)) rest
    have sub : digit b.1 j = 0 ∨ digit b.1 j ∈ xs :=
      right.imp_right (fun mem => leftover mem)
    have eq : digit (mux (unitMask n) (c :: cs) xs).1 j =
        digit a.1 j ^^^ (digit (a.1 ^^^ b.1) j &&& digit c j) := by
      rw [mux]
      exact (digit_xor _ _ _).trans (congrArg (digit a.1 j ^^^ ·) (digit_and _ _ _))
    rw [eq]
    rcases selectors c (List.mem_cons_self ..) with bit|bit
    · rw [bit,Nat.and_zero,Nat.xor_zero]
      exact left
    · rw [bit,digit_full,digit_xor,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
      exact sub

def bounded (s : Site) : Prop := s.i < 16 ∧ ∀ x ∈ s.xs, x < 4096

def chosenDigit (d n j : Nat) (s : Site) : Nat :=
  digit (mux (unitMask n) (s.cols.map (spread d (unitMask n))) s.xs).1 j

theorem chosen_valid {d n j : Nat} (hj : j < n) {s : Site} (h : bounded s) :
    chosenDigit d n j s = 0 ∨ chosenDigit d n j s ∈ s.xs := by
  apply mux_digit hj h.2
  intro c hc
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
  exact digit_spread_cases _ _ hj

theorem chosen_bound {d n j : Nat} (hj : j < n) {s : Site} (h : bounded s) :
    chosenDigit d n j s ≤ 4095 := by
  rcases chosen_valid (d := d) hj h with a|a
  · omega
  · have := h.2 _ a
    omega

inductive Choice : List Site → Nat → Nat → Prop where
  | nil : Choice [] 0 0
  | cons {s : Site} {x t y : Nat} {ss : List Site} :
    (x = 0 ∨ x ∈ s.xs) → Choice ss t y → Choice (s :: ss) (x+t) (s.i*x+y)

theorem total_digits {d n : Nat} {ss : List Site}
    (count : ss.length ≤ 16) (bound : ∀ s ∈ ss, bounded s) :
    ∀ j < n,
      let data := total d (unitMask n) ss
      Choice ss (digit data.1 j) (digit data.2 j) ∧
        digit data.1 j ≤ 4095*ss.length ∧ digit data.2 j ≤ 61425*ss.length := by
  induction ss with
  | nil =>
    intro j _
    simpa [total,digit_zero] using Choice.nil
  | cons s ss ih =>
    rw [List.length_cons] at count
    have rest := ih (by omega) (fun a ha => bound a (List.mem_cons_of_mem s ha))
    have bs := bound s (List.mem_cons_self ..)
    let x := (mux (unitMask n) (s.cols.map (spread d (unitMask n))) s.xs).1
    let v := total d (unitMask n) ss
    have bx (i : Nat) (hi : i < n) : digit x i ≤ 4095 := chosen_bound hi bs
    have wx (i : Nat) (hi : i < n) : s.i * digit x i ≤ 61425 :=
      Nat.mul_le_mul (show s.i ≤ 15 from Nat.le_of_lt_succ bs.1) (bx i hi)
    have mul (i : Nat) (hi : i < n) : digit (s.i * x) i = s.i * digit x i :=
      digit_mul (fun r hr => Nat.lt_of_le_of_lt (wx r hr) (by decide)) i hi
    have st (i : Nat) (hi : i < n) : digit x i + digit v.1 i < 1048576 := by
      have a := bx i hi
      have z : digit v.1 i ≤ 4095*ss.length := (rest i hi).2.1
      omega
    have sw (i : Nat) (hi : i < n) : digit (s.i*x) i + digit v.2 i < 1048576 := by
      rw [mul _ hi]
      have a := wx _ hi
      have z : digit v.2 i ≤ 61425*ss.length := (rest i hi).2.2
      omega
    intro j hj
    dsimp only [total]
    rw [digit_add st j hj,digit_add sw j hj,mul _ hj,List.length_cons]
    have left : Choice ss (digit v.1 j) (digit v.2 j) := (rest j hj).1
    have sz : digit v.1 j ≤ 4095*ss.length := (rest j hj).2.1
    have sm : digit v.2 j ≤ 61425*ss.length := (rest j hj).2.2
    exact ⟨Choice.cons (chosen_valid (d := d) hj bs) left,
      by have := bx j hj; omega,by have := wx j hj; omega⟩

theorem compare_field {x y m j : Nat} (h : x &&& m = y &&& m)
    (active : digit m j = 1048575) : digit x j = digit y j := by
  have a := congrArg (fun t => digit t j) h
  simpa only [digit_and, active, digit_full] using a

theorem Group.sound {g : Group} {y : Nat} (ok : g.ok = true)
    (hit : g.out.testBit y = true) : Choice g.sites g.t y := by
  simp only [Group.ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨small,size⟩,dim⟩,limit⟩,count⟩,bounds⟩,t⟩,w⟩ := ok
  simp only [Group.out,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨off,bit⟩ := hit
  let j := y-g.start
  have hj : j < g.n := by
    apply Nat.lt_of_not_ge
    intro h
    have gt : g.want < 2^j := by
      rw [Nat.shiftLeft_eq,Nat.one_mul] at limit
      exact Nat.lt_of_lt_of_le limit (Nat.pow_le_pow_right (by decide) h)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow gt).symm.trans bit)
  have on := digit_wanted dim hj bit
  have a := compare_field t on
  have b := compare_field w on
  rw [digit_const hj (by omega : g.t < 1048576)] at a
  rw [digit_sequence size hj,show j+g.start = y by omega] at b
  rw [←a,←b]
  exact (total_digits count bounds j hj).1

#print axioms SunSixteen.Group.sound
end SunSixteen
