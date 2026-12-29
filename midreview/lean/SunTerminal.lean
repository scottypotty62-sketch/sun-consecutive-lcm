import SunBaseline
import SunGood
import SunChecks23
import SunChecks32

/-!
# Four positive divisors for the actual intermediate-range endgame

The proof uses the stored numerical supports, verified entirely by the
kernel, for a smaller set of targets that includes every target needed by
the virtual baseline. It never invokes the external audit programs.
-/

namespace SunTerminal
open SunPack SunFour
set_option maxHeartbeats 1000000

def forLength (k : ℕ) : Plan := if k ≤ 32 then plan23 else plan32

def cutoff (k D₀ : ℕ) : ℕ :=
  let z := forLength k
  (z.U-z.L-2)*D₀/(k-1)

def terminal (k p D D₀ : ℕ) : Endgame :=
  let z := forLength k
  baseline z.d.F (k-1) p D z.L z.U (cutoff k D₀)

/-- These are just the counting constraints on the reserved starts.
D₀ is a guaranteed lower bound for their distance D. -/
structure Space (k p D D₀ : ℕ) : Prop where
  bottom : 23 ≤ k
  top : k ≤ 49
  room : p+D+1 ≤ k-1
  start : (forLength k).lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 10
  limit : D ≤ (forLength k).hi

private theorem constants (k : ℕ) :
    let z := forLength k
    Good z ∧ RangeOK z (2*z.L) (z.L+z.U+2) ∧
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*10 ≤ z.budget := by
  unfold forLength
  split
  · exact ⟨good23,checked23,by decide,by decide,by decide,by decide⟩
  · exact ⟨good32,checked32,by decide,by decide,by decide,by decide⟩

theorem certified {k p D D₀ : ℕ} (s : Space k p D D₀) :
    Ready (terminal k p D D₀) (k-1) ∧ Local (terminal k p D D₀) := by
  let z := forLength k
  let N := cutoff k D₀
  obtain ⟨good,ran,lo,hi,wide,bud⟩ := constants k
  have hd : 2 ≤ D := lo.trans (s.start.trans s.ordered)
  have limit : (k-1)*N ≤ (z.U-z.L-2)*D₀ := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have cost : (k-1)*N ≤ z.budget :=
    limit.trans ((Nat.mul_le_mul_left _ s.bound).trans bud)
  have cut : (z.L+2)*D+(k-1)*N ≤ z.U*D := by
    have t := limit.trans (Nat.mul_le_mul_left _ s.ordered)
    have eq : (z.L+2)*D+(z.U-z.L-2)*D = z.U*D := by
      rw [← Nat.add_mul,show z.L+2+(z.U-z.L-2)=z.U by change z.L+2 ≤ z.U at wide; omega]
    exact (Nat.add_le_add_left t _).trans eq.le
  refine ⟨ready hd s.room cut,?_⟩
  intro a b alo ahi blo bhi total h hn hp
  have env := envelope (F := z.d.F) (U := z.U) (L := z.L) (N := N) hd s.room
  have scaled : (a+b)*D < (2*z.L+4)*D+(k-1)*N :=
    (Nat.mul_le_mul_right D total).trans_lt env
  have size : a+b ≤ z.L+z.U+1 := by
    by_contra! bad
    have e := Nat.mul_le_mul_right D (show z.L+z.U+2 ≤ a+b by omega)
    linarith only [e,scaled,cut]
  have cash : (a+b-(2*z.L+4))*D ≤ z.budget := by
    rw [Nat.sub_mul]
    omega
  exact SunPack.split good ran (by omega : 0<D) (s.start.trans s.ordered) s.limit
    (s.limit.trans hi) alo ahi blo bhi size cash h hn hp

/-- The full terminal result, with no remaining finite-table hypothesis. -/
theorem finish {k p D D₀ R B : ℕ} (s : Space k p D D₀)
    (hr : R ≤ cutoff k D₀) (hb : B ≤ (k-1)*R) :
    let f := terminal k p D D₀
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
      (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧
      u+x+v+y = f.T+R ∧ p*u+(p+1)*x+(p+D)*v+(p+D+1)*y=f.Z+B :=
  correctLocal (certified s).1 (certified s).2 hr hb

#print axioms SunTerminal.certified
#print axioms SunTerminal.finish
end SunTerminal
