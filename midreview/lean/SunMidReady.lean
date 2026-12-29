import SunTerminal
import SunMidBlock
import SunBase
import Mathlib.Tactic.IntervalCases

/-!
# Weighted blocks with the concrete terminal test discharged

The only required slot divisibilities concern the ordinary moves. The
four final positions use the certified support selected by length.
-/

namespace SunMiddle
open SunFour SunTerminal SunBlock SunAffine SunTotals

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem supports {k : ℕ} (lo : 23 ≤ k) (hi : k ≤ 49) :
    (forLength k).d.F ∣ SunExact.G k := by
  interval_cases k <;> decide +kernel

def Fits (k : ℕ) (s : Site) : Prop :=
  ∀ i : Fin k, i.val=s.i → s.F ∣ Nat.lcm (SunExact.G k) (cap i)

def Free (k : ℕ) (ts : List Move) : Prop :=
  ∀ t ∈ ts, Fits k t.step.x ∧ Fits k t.step.y

theorem allFree {k p D D₀ : ℕ} {ts : List Move}
    (s : Space k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal k p D D₀).F ∣ SunExact.G k := supports s.bottom s.top
  induction ts with
  | nil =>
    intro b hb i _
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> exact f.trans (Nat.dvd_lcm_left _ _)
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb i eq
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · exact x i eq
    · exact y i eq
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht i eq

theorem applySchedule {k p D D₀ n r R B : ℕ} {a : Region} {ts : List Move}
    {f : Endgame} (finish : f=terminal k p D D₀)
    (fixed : List Row) (hr : 0 < r) (s : Space k p D D₀)
    (plan : Valid (k-1) f a ts) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (slots f ts).map Slot.site).Perm (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (free : Free k ts)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (slots f ts)) + f.T + R ≤ (k-1).factorial)
    (target : (mass fixed + mass (base (slots f ts)) + f.T + R) * r +
      (moment fixed + moment (base (slots f ts)) + f.Z + B) = n) :
    Block k n (SunExact.G k) := by
  subst f
  obtain ⟨ok,table⟩ := certified s
  exact build fixed hr ok table plan initial perm already (allFree s free) guarded small target

#print axioms SunMiddle.supports
#print axioms SunMiddle.applySchedule
end SunMiddle
