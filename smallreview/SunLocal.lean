import SunRows

/-!
# Local support for the progression argument

Private work for Scott Patterson, OpenAI Codex. Sun's consecutive-product
LCM problem. Arithmetic coefficients here are absolute, while set bit x
describes moment Z + b*x. A complete bit at scale b covers b consecutive
moments starting there. The latter convention permits iterated blocking.
-/

open Finset SunSupports SunRows

namespace SunLocal

variable {k : ℕ} {d : Fin k → ℕ} {J K : Finset (Fin k)}
variable {S T U V b q X Y W : ℕ}

def Legal (d : Fin k → ℕ) (i : Fin k) (a : ℕ) : Prop :=
  0 < a ∧ d i ∣ a ∧ a ∣ Cap i

instance instDecLegal (d : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    Decidable (Legal d i a) := by unfold Legal; infer_instance

/-- Witness restricted to a set of indices. Values elsewhere are immaterial. -/
def Piece (d : Fin k → ℕ) (J : Finset (Fin k)) (S U : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i ∈ J, Legal d i (a i)) ∧
    (∑ i ∈ J, a i) = S ∧ (∑ i ∈ J, a i * i.val) = U

theorem Piece.join (a : Piece d J S U) (c : Piece d K T V) (h : Disjoint J K) :
    Piece d (J ∪ K) (S+T) (U+V) := by
  obtain ⟨f, hf, fs, fu⟩ := a
  obtain ⟨g, hg, gs, gu⟩ := c
  let t := fun i => if i ∈ J then f i else g i
  have l : ∀ i ∈ J, t i = f i := fun i hi => if_pos hi
  have r : ∀ i ∈ K, t i = g i := fun i hi =>
    if_neg (fun hz => disjoint_left.mp h hz hi)
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hj | hk
    · rw [l _ hj]
      exact hf i hj
    · rw [r _ hk]
      exact hg i hk
  · rw [sum_union h, sum_congr rfl l, sum_congr rfl r, fs, gs]
  · rw [sum_union h,
        sum_congr rfl (fun i hi => congrArg (· * i.val) (l i hi)),
        sum_congr rfl (fun i hi => congrArg (· * i.val) (r i hi)), fu, gu]

theorem Piece.whole (a : Piece d univ S U) : HasMoment d S U := by
  obtain ⟨f, hf, fs, fu⟩ := a
  exact ⟨f, fun i => hf i (mem_univ i), fs, fu⟩

theorem pieceEmpty (d : Fin k → ℕ) : Piece d ∅ 0 0 :=
  ⟨fun _ => 0, by simp⟩

theorem pieceOne {i : Fin k} {a : ℕ} (h : Legal d i a) :
    Piece d {i} a (a*i.val) := by
  refine ⟨fun _ => a, ?_⟩
  simpa using h

def Cloud (d : Fin k → ℕ) (J : Finset (Fin k)) (S U b X : ℕ) : Prop :=
  ∀ x : ℕ, X.testBit x = true → Piece d J S (U + b*x)

def Full (d : Fin k → ℕ) (J : Finset (Fin k)) (S U b X : ℕ) : Prop :=
  ∀ x : ℕ, X.testBit x = true → ∀ a < b, Piece d J S (U + b*x + a)

theorem Cloud.unit (h : Cloud d J S U 1 X) : Full d J S U 1 X := by
  intro x hx a ha
  have : a = 0 := by omega
  rw [this, Nat.add_zero]
  exact h x hx

/-- At each marked output index the input bits supply every low digit. -/
def Blocks (q X Y W : ℕ) : Prop :=
  ∀ j : ℕ, W.testBit j = true → ∀ r < q, ∃ x y : ℕ,
    X.testBit x = true ∧ Y.testBit y = true ∧ x+q*y = q*j+r

theorem Full.merge (A : Full d J S U b X) (B : Cloud d K T V (b*q) Y)
    (ds : Disjoint J K) (hb : 0 < b) (m : Blocks q X Y W) :
    Full d (J ∪ K) (S+T) (U+V) (b*q) W := by
  intro j hj r hr
  have bound : r/b < q := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.mul_comm])
  obtain ⟨x, y, hx, hy, hxy⟩ := m j hj (r/b) bound
  have h := (A x hx (r%b) (Nat.mod_lt _ hb)).join (B y hy) ds
  have e : U + b*x + r%b + (V + b*q*y) = U+V+b*q*j+r := by
    calc
      _ = U+V + b*(x+q*y) + r%b := by ring
      _ = U+V + b*(q*j + r/b) + r%b := by rw [hxy]
      _ = U+V + b*q*j + (r%b + b*(r/b)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  rwa [e] at h

theorem Full.finish {lo hi : ℕ} (A : Full d univ S U b X) (hb : 0 < b)
    (h : ∀ j, lo ≤ j → j < hi → X.testBit j = true) :
    Span d S (U+b*lo) (U+b*hi) := by
  intro z l r
  have pu : U ≤ z := by omega
  let n := z - U
  have low : lo ≤ n/b := (Nat.le_div_iff_mul_le hb).mpr (by
    rw [Nat.mul_comm]
    dsimp [n]
    omega)
  have high : n/b < hi := (Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [Nat.mul_comm]
    dsimp [n]
    omega)
  have a := (A _ (h _ low high) _ (Nat.mod_lt n hb)).whole
  have hz : U+b*(n/b)+n%b = z := by
    rw [Nat.add_assoc, Nat.add_comm (b*(n/b)), Nat.mod_add_div]
    exact Nat.add_sub_of_le pu
  rwa [hz] at a

/-- Natural-number bitset of a half-open interval. -/
def stripe (lo hi : ℕ) := (2^(hi-lo)-1 : ℕ) <<< lo

theorem bitStripe {lo hi j : ℕ} :
    (stripe lo hi).testBit j = true ↔ lo ≤ j ∧ j < hi := by
  simp only [stripe, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
             Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem bitSub {u v i : ℕ} (h : u &&& v = u) (hu : u.testBit i = true) :
    v.testBit i = true := by
  have eq := congrArg (fun x : ℕ => x.testBit i) h
  simpa only [Nat.testBit_and, hu, Bool.true_and] using eq

theorem Full.stripe {lo hi : ℕ} (A : Full d univ S U b X) (hb : 0 < b)
    (h : stripe lo hi &&& X = stripe lo hi) : Span d S (U+b*lo) (U+b*hi) :=
  A.finish hb (fun _ l r => bitSub h (bitStripe.mpr ⟨l,r⟩))

/-- Bitwise union of a list of terms. -/
def gather (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => f i ||| gather f is

theorem pick {f : ℕ → ℕ} {l : List ℕ} {i : ℕ}
    (h : (gather f l).testBit i = true) : ∃ t ∈ l, (f t).testBit i = true := by
  induction l with
  | nil => simp [gather] at h
  | cons j js ih =>
    simp only [gather, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hj | hj
    · exact ⟨j,List.mem_cons_self,hj⟩
    · obtain ⟨t, ht, ht'⟩ := ih hj
      exact ⟨t,List.mem_cons_of_mem j ht,ht'⟩

/-- Witnesses may supply an arbitrary sublist of low quotients. -/
theorem blocksOfChecks (L : ℕ → List ℕ)
    (a : ∀ r < q, ∀ x ∈ L r, X.testBit (q*x+r) = true)
    (c : ∀ r < q, W &&& gather (fun h => Y <<< h) (L r) = W) :
    Blocks q X Y W := by
  intro j hj r hr
  obtain ⟨h, hl, e⟩ := pick (bitSub (c r hr) hj)
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at e
  refine ⟨q*h+r, j-h, a _ hr _ hl, e.2, ?_⟩
  calc
    _ = q*(h+(j-h))+r := by ring
    _ = _ := by rw [Nat.add_sub_of_le e.1]

/-- A table of supports parametrized by normalized excess in total mass. -/
def Plane (d : Fin k → ℕ) (J : Finset (Fin k)) (S U b : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ t, Cloud d J (S + b*t) U b (F t)

def start (s : ℕ) : ℕ := if s = 0 then 1 else 0

theorem startOK (d : Fin k → ℕ) (b : ℕ) : Plane d ∅ 0 0 b start := by
  intro s z hz
  by_cases h : s = 0
  · subst s
    simp only [start, if_true, Nat.testBit_one_eq_true_iff_self_eq_zero] at hz
    simpa [hz] using pieceEmpty d
  · simp [start,h] at hz

def step (i : Fin k) (L : List ℕ) (F : ℕ → ℕ) (s : ℕ) : ℕ :=
  gather (fun x => if x ≤ s then F (s-x) <<< (i.val*x) else 0) L

theorem Plane.step {i : Fin k} {m : ℕ} {L : List ℕ} {F G : ℕ → ℕ}
    (c : Plane d J S U b F) (fresh : i ∉ J)
    (a : ∀ x ∈ L, Legal d i (m+b*x))
    (h : ∀ s, G s &&& SunLocal.step i L F s = G s) :
    Plane d (J ∪ {i}) (S+m) (U+m*i.val) b G := by
  intro s z hz
  obtain ⟨x,hx,e⟩ := pick (bitSub (h s) hz)
  by_cases xs : x ≤ s
  · simp only [if_pos xs, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at e
    have zd : z ≥ i.val*x := e.1
    have ds : Disjoint J {i} := by simpa using fresh
    have p := (c _ _ e.2).join (pieceOne (a x hx)) ds
    have hs : S+b*(s-x)+(m+b*x) = S+m+b*s := by
      calc
        _ = S+m+b*((s-x)+x) := by ring
        _ = _ := by rw [Nat.sub_add_cancel xs]
    have hu : U+b*(z-i.val*x)+(m+b*x)*i.val = U+m*i.val+b*z := by
      calc
        _ = U+m*i.val+b*((z-i.val*x)+i.val*x) := by ring
        _ = _ := by rw [Nat.sub_add_cancel zd]
    rwa [hs,hu] at p
  · simp [xs] at e

end SunLocal

#print axioms SunLocal.Full.merge
#print axioms SunLocal.Full.stripe
#print axioms SunLocal.blocksOfChecks
#print axioms SunLocal.Plane.step
