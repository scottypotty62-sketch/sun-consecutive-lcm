import SunRebase
import SunProfileNet
import SunMidReady

/-!
# Single profile for all sites of a block

Site i may use divisors of the lcm of the common modulus with its
factorial cap. Different certified moduli can supply a shared relative
error estimate over the same dyadic intervals.
-/

namespace SunProfile
open SunAffine
set_option maxHeartbeats 1000000

def modulus (k i : ℕ) : ℕ :=
  Nat.lcm (SunExact.G k) (i.factorial * (k-1-i).factorial)

def change (p : Grid) (F : ℕ) : Grid := { p with F := F }

def Field (k : ℕ) (p : Grid) : Prop :=
  ∀ i, i < k → Denominators (change p (modulus k i))

def dominates (p q : Grid) (i : ℕ) : ℕ → Bool
  | 0 => decide (ratio p i ≤ ratio q i)
  | n+1 => decide (ratio p (i+n+1) ≤ ratio q (i+n+1)) && dominates p q i n

def conforms (p q : Grid) : Bool :=
  decide (q.bottom ≤ p.bottom ∧ p.top ≤ q.top) && dominates p q p.bottom (p.top-p.bottom)

def supported (k : ℕ) (p : Grid) (qs : List Grid) : Bool :=
  qs.all (conforms p) && (List.range k).all fun i =>
    qs.any fun q => decide (q.F ∣ modulus k i)

private theorem good_ratio {p q : Grid} {i j n : ℕ} (h : dominates p q i n = true)
    (lo : i ≤ j) (hi : j ≤ i+n) : ratio p j ≤ ratio q j := by
  induction n with
  | zero =>
    have e : j=i := by omega
    rw [e]
    rw [dominates] at h
    exact of_decide_eq_true h
  | succ n ih =>
    rw [dominates] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = i+n+1
    · rw [e]
      exact of_decide_eq_true a
    · exact ih b (by omega)

theorem extend {q : Grid} {F : ℕ} (net : Denominators q) (dv : q.F ∣ F) :
    Denominators (change q F) := by
  intro j lo hi z l u
  obtain ⟨d,p,m,h,g⟩ := net j lo hi z l u
  exact ⟨d,p,m.trans dv,h,g⟩

theorem common {k : ℕ} {q : Grid} (net : Denominators q) (dv : q.F ∣ SunExact.G k) :
    Field k q := fun _ _ => extend net (dv.trans (Nat.dvd_lcm_left _ _))

theorem shared {k : ℕ} {p : Grid} {qs : List Grid} (cert : Certified qs)
    (ok : supported k p qs = true) : Field k p := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  intro i h j lo hi z l u
  obtain ⟨q,hq,dv⟩ := ok.2 i (List.mem_range.mpr h)
  have cover := ok.1 q hq
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at cover
  change p.bottom ≤ j at lo
  change j ≤ p.top at hi
  obtain ⟨d,pos,div,le,bound⟩ := cert q hq j (cover.1.1.trans lo) (hi.trans cover.1.2) z l u
  have rel : (ratio p j : ℚ) ≤ ratio q j := by
    exact_mod_cast good_ratio cover.2 lo (by omega)
  have gap := mul_le_mul_of_nonneg_right rel (sub_nonneg.mpr le)
  refine ⟨d,pos,div.trans dv,le,?_⟩
  change (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d
  linarith only [gap,bound]

private theorem checks_change (p : Grid) (F i n : ℕ) (a b h : ℚ) :
    checks (change p F) a b h i n = checks p a b h i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checks,checks,ih]
    rfl

private theorem good_change {p : Grid} {a b l h : ℚ} (F : ℕ) (ok : Good p a b l h) :
    Good (change p F) a b l h := by
  obtain ⟨i,j,e⟩ := ok
  refine ⟨i,j,?_⟩
  unfold test at *
  rw [checks_change]
  exact e

theorem supply {k : ℕ} {p : Grid} {m : Step} {s : Site} (field : Field k p)
    (i : s.i < k) (F : s.F=modulus k s.i)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) : Net m s :=
  net (field s.i i) (good_change _ ok) hb (by rw [F]; exact dvd_refl _)

theorem fits {k : ℕ} {s : Site} (h : s.F = modulus k s.i) : SunMiddle.Fits k s := by
  intro i e
  rw [h,← e]
  exact dvd_refl _

#print axioms shared
#print axioms supply
end SunProfile
