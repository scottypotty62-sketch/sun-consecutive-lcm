import SunSweep

/-!
# Certified chains of periodic intervals

At each step the certificate selects an available interval and one of
its two orientations. The checker computes exactly how far the current
coverage extends. A successful chain proves the entire common period.
-/

namespace SunBands
open SunRows
set_option maxHeartbeats 1400000

structure Arc where
  m : ℕ
  a : ℕ
  b : ℕ

inductive Book where
  | leaf (m c : ℕ) (xs : List (ℕ × ℕ))
  | fork (l r : Book)

def Certified (k T : ℕ) : Book → Prop
  | .leaf m c xs => ∀ b ∈ xs, Run k T m (c+b.1) (c+b.2)
  | .fork l r => Certified k T l ∧ Certified k T r

def find : Book → ℕ → Arc
  | .leaf m c xs, i =>
    match xs[i]? with
    | none => ⟨m,0,0⟩
    | some b => ⟨m,c+b.1,c+b.2⟩
  | .fork l r, i => if i%2=0 then find l (i/2) else find r (i/2)

theorem lookup {k T : ℕ} {book : Book} (h : Certified k T book) (i : ℕ) :
    Run k T (find book i).m (find book i).a (find book i).b := by
  induction book generalizing i with
  | leaf m c xs =>
    rw [find]
    split
    · intro x l u
      exact False.elim (Nat.not_lt_zero _ u)
    next b e =>
      rw [Certified] at h
      exact h b (List.mem_of_getElem? e)
  | fork l r ih jh =>
    rw [Certified] at h
    rw [find]
    split
    · exact ih h.1 _
    · exact jh h.2 _

def width (a : Arc) (x : ℕ) (r : Bool) : ℕ :=
  let off := if r then (x+(a.b-1))%a.m else (x+a.m-a.a%a.m)%a.m
  a.b-a.a-off

def endpoint (T : ℕ) (a : Arc) (x : ℕ) (r : Bool) : ℕ :=
  if a.m ∣ T then x+width a x r else x

private theorem shift_mod (x a : ℕ) {m : ℕ} (hm : 0 < m) :
    x ≡ a+(x+m-a%m)%m [MOD m] := by
  change x%m = (a+(x+m-a%m)%m)%m
  rw [Nat.add_mod_mod]
  conv_rhs => rw [Nat.add_mod]
  rw [Nat.add_mod_mod]
  have h : a%m+(x+m-a%m) = x+m := by have := Nat.mod_lt a hm;omega
  rw [h,Nat.add_mod_right]

theorem interval {k T : ℕ} {a : Arc} (ht : 0 < T)
    (ok : Run k T a.m a.a a.b) (x : ℕ) (r : Bool) :
    Run k T T x (endpoint T a x r) := by
  unfold endpoint
  split
  next dv =>
    have pos : 0 < a.m := Nat.pos_of_dvd_of_pos dv ht
    cases r with
    | false =>
      let d := (x+a.m-a.a%a.m)%a.m
      change Run k T T x (x+(a.b-a.a-d))
      by_cases h : a.a+d < a.b
      · exact (ok.trim (show a.a ≤ a.a+d by omega) le_rfl).translate
          dv (shift_mod _ _ pos) (by omega)
      · intro y l u
        omega
    | true =>
      let d := (x+(a.b-1))%a.m
      change Run k T T x (x+(a.b-a.a-d))
      by_cases h : a.a+d < a.b
      · have multiple : a.m ∣ a.b-d-1+x := by
          have e : a.b-d-1+x = a.m*((x+(a.b-1))/a.m) := by
            have := Nat.mod_add_div (x+(a.b-1)) a.m
            unfold d at *
            omega
          exact e ▸ (dvd_mul_right a.m _)
        have prior := (ok.trim le_rfl (show a.b-d ≤ a.b by omega)).reverse
          (c := x) (d := x+(a.b-a.a-d)) ht dv multiple (by omega)
        exact fun y lo hi => (prior y lo hi).induce dv (Nat.ModEq.refl _)
      · intro y l u
        omega
  · intro y l u
    omega

/-- Low bit chooses the orientation. The next 23 bits address the book. -/
def walk (T : ℕ) (book : Book) : ℕ → ℕ → ℕ → ℕ
  | 0, _,x => x
  | n+1, code,x =>
    walk T book n (code >>> 24)
      (endpoint T (find book ((code >>> 1) &&& 8388607)) x (code%2==1))

theorem chain {k T : ℕ} {book : Book} (ht : 0 < T) (h : Certified k T book)
    (n code x : ℕ) : Run k T T x (walk T book n code x) := by
  induction n generalizing x code with
  | zero =>
    rw [walk]
    intro y l u
    omega
  | succ n ih =>
    rw [walk]
    exact (interval ht (lookup h _) x _).join (ih _ _) le_rfl

theorem chunk {k T : ℕ} {book : Book} (ht : 0 < T) (h : Certified k T book)
    (n code : ℕ) {x y : ℕ} (reached : y ≤ walk T book n code x) :
    Run k T T x y :=
  (chain ht h n code x).trim le_rfl reached

theorem connect {k T x y z : ℕ} (a : Run k T T x y) (b : Run k T T y z) :
    Run k T T x z := a.join b le_rfl

theorem finish {k T : ℕ} (ht : 0 < T) (ok : Run k T T 0 T) : Cover k :=
  ⟨T,ht,fun z hz => ok z (Nat.zero_le _) hz z (Nat.ModEq.refl _)⟩

#print axioms interval
#print axioms chunk
#print axioms finish
end SunBands
