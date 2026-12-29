import SunReflect

/-!
# Lifting intervals of residues, complementing and subtracting certified runs

This file proves the global coverage step independently of local computation
of attainable moments. The final modulus may be much larger than any row
period. Everything is over naturals and every endpoint is half open.
-/
open SunSupports
namespace SunRows

/-- A whole congruence class is good at the final common period T. -/
def Good (k T m x : ℕ) : Prop := ∀ z, z ≡ x [MOD m] → Hit k T z

/-- A chosen representative of an interval need not be reduced modulo m. -/
def Run (k T m a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → Good k T m x

theorem Good.induce {k T m x u y : ℕ} (h : Good k T m x)
    (d : m ∣ u) (e : y ≡ x [MOD m]) : Good k T u y :=
  fun z hz => h z ((hz.of_dvd d).trans e)

theorem run_of_span {k T P R S lo hi : ℕ} {d : Fin k → ℕ}
    (c : Conditions T P R S d) (s : Span d S lo hi) :
    Run k T (S*P) (S*R+lo) (S*R+hi) := by
  intro x l h z eq
  apply span_hit (Z := x-S*R) c s (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show S*R ≤ x by omega)]

theorem Run.trim {k T m a b c d : ℕ} (p : Run k T m a b)
    (l : a ≤ c) (h : d ≤ b) : Run k T m c d :=
  fun x lo hi => p x (l.trans lo) (hi.trans_le h)

theorem Run.join {k T m a b c d : ℕ} (p : Run k T m a b)
    (q : Run k T m c d) (l : c ≤ b) : Run k T m a d := by
  intro x lo hi
  by_cases e : x < b
  · exact p x lo e
  · exact q x (by omega) hi

theorem Run.translate {k T m a b c d u : ℕ} (p : Run k T m a b)
    (div : m ∣ u) (start : c ≡ a [MOD m]) (width : a+d ≤ b+c) :
    Run k T u c d := by
  intro x lo hi
  apply (p (a+(x-c)) (by omega) (by omega)).induce div
  have s := start.add_right (x-c)
  rwa [Nat.add_sub_of_le lo] at s

theorem Good.reflect {k T m x y : ℕ} (h : Good k T m x)
    (pos : 0 < T) (d : m ∣ T) (e : m ∣ x+y) : Good k T m y := by
  intro z hz
  let w := T - z%T
  have sum : T ∣ w+z := by
    have q : T ∣ w+z%T := by
      dsimp [w]
      rw [Nat.sub_add_cancel (Nat.mod_lt z pos).le]
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.add_mod_mod]
    exact Nat.mod_eq_zero_of_dvd q
  have e' : w+z ≡ x+y [MOD m] := (Nat.modEq_zero_iff_dvd.mpr
    (d.trans sum)).trans (Nat.modEq_zero_iff_dvd.mpr e).symm
  exact SunRows.reflect (h w (Nat.ModEq.add_right_cancel hz e')) sum

theorem Run.reverse {k T m a b c d : ℕ} (p : Run k T m a b)
    (pos : 0 < T) (dv : m ∣ T) (start : m ∣ b-1+c)
    (width : a+d ≤ b+c) : Run k T m c d := by
  intro y lo hi
  let x := b-1-(y-c)
  have xx : x+y = b-1+c := by dsimp [x]; omega
  apply (p x (by omega) (by omega)).reflect pos dv
  rwa [xx]

/-- A gap list may be redundant, unsorted or overlapping. -/
abbrev Ranges := List (ℕ × ℕ)
def Inside (x : ℕ) (g : Ranges) : Prop := ∃ j ∈ g, j.1 ≤ x ∧ x < j.2

def Screen (k T m : ℕ) (g : Ranges) : Prop :=
  ∀ z, z < T → Hit k T z ∨ Inside (z % m) g

theorem Screen.start (k T m : ℕ) (pos : 0 < m) : Screen k T m [(0,m)] :=
  fun z _ => Or.inr ⟨(0,m),by simp,Nat.zero_le _,Nat.mod_lt z pos⟩

theorem Screen.finish {k T m : ℕ} (p : Screen k T m []) (pos : 0 < T) : Cover k := by
  refine ⟨T,pos,fun z hz => (p z hz).resolve_right ?_⟩
  rintro ⟨i,h,_⟩
  exact List.not_mem_nil h

theorem Screen.lift {k T m n : ℕ} {g h : Ranges} (p : Screen k T m g)
    (d : m ∣ n) (pos : 0 < n)
    (copy : ∀ x, x < n → Inside (x % m) g → Inside x h) : Screen k T n h := by
  intro z hz
  apply (p z hz).imp_right
  intro a
  apply copy _ (Nat.mod_lt z pos)
  rwa [Nat.mod_mod_of_dvd _ d]

def cut (a b : ℕ) (g : Ranges) : Ranges :=
  g.flatMap fun j =>
    (if j.1 < min j.2 a then [(j.1,min j.2 a)] else []) ++
    (if max j.1 b < j.2 then [(max j.1 b,j.2)] else [])

theorem Screen.subtract {k T m a b : ℕ} {g : Ranges} (p : Screen k T m g)
    (r : Run k T m a b) : Screen k T m (cut a b g) := by
  intro z hz
  rcases p z hz with yes | ⟨j,hj,l,u⟩
  · exact Or.inl yes
  by_cases lo : a ≤ z % m
  · by_cases hi : z % m < b
    · exact Or.inl (r _ lo hi z (Nat.mod_modEq z m).symm)
    · right
      refine ⟨(max j.1 b,j.2),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
        (Or.inr ?_)⟩,max_le l (by omega),u⟩
      simp [show max j.1 b < j.2 by omega]
  · right
    refine ⟨(j.1,min j.2 a),List.mem_flatMap.mpr ⟨j,hj,List.mem_append.mpr
      (Or.inl ?_)⟩,l,lt_min u (by omega)⟩
    simp [show j.1 < min j.2 a by omega]
end SunRows
#print axioms SunRows.run_of_span
#print axioms SunRows.Run.reverse
#print axioms SunRows.Screen.lift
#print axioms SunRows.Screen.subtract
#print axioms SunRows.Screen.finish
