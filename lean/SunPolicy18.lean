import SunRational
import SunPrices
import SunAnchor
import SunActive18
import SunDouble18
import Sun18High

/-!
# A decision tree for the adaptive scale

Every leaf either keeps the first block or gives a scale, a new anchor
and a bound on the number of occupied positions. A test of divisibility
at an internal node covers both possible answers. The numerical routing
problem is independent of the target integer.
-/

namespace SunAdjust18
open SunAdjust
open SunStart SunMiddle
open Sun18Criterion (High HighA)
set_option maxHeartbeats 1200000

structure Choice where
  m : ℕ
  d : ℕ
  P : ℕ
  l : ℕ
  q : ℕ
  D : ℕ
deriving DecidableEq

def Choice.slope (o : Choice) (S : ℕ) := o.m*(S/o.d)

structure Family where
  S : ℕ
  P : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  fields : List (ℕ × ℕ)
  baseL : ℕ
  baseQ : ℕ
  jobs : List Choice

def Family.stay (z : Family) : Choice := ⟨1,1,z.P,z.baseL,z.baseQ,0⟩

def Jobs (k : ℕ) (z : Family) : Prop :=
  ∀ j ∈ z.jobs, High k j.m (j.slope z.S) j.P j.l j.q j.D

def Safe (k : ℕ) (z : Family) : Prop :=
  3 ≤ k ∧ 0 < z.S ∧ z.S ≤ (k-1).factorial ∧
  6 ≤ z.P ∧ (k-1).factorial < (z.u+1)*(z.u+1) ∧
  (k-1).factorial ≤ z.v*z.v*z.v ∧ (k-1).factorial < 2^z.w ∧
  initTest k z.fields = true ∧ z.stay ∈ z.jobs

instance (k : ℕ) (z : Family) : Decidable (Safe k z) := by unfold Safe;infer_instance

def Adequate (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Prop :=
  let E := z.u+7*z.v
  HighA k o.m (o.slope z.S) e (Sun18Criterion.fullMass k (c+E)) (Sun18Criterion.fullSkew k (deviation (k-1) i*c+(k-1)*E)) o.l o.q o.D

instance (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Decidable (Adequate k z o e i c) := by
  unfold Adequate HighA
  dsimp only
  infer_instance

inductive Tree
  | keep
  | move (o : Choice) (j : ℕ)
  | test (p b : ℕ) (no yes : Tree)

def moveOK (k : ℕ) (z : Family) (i : ℕ) (xs : List Cell) (o : Choice) (j : ℕ) : Bool :=
  let e := SunAdjust18.shiftCost (k-1) i o.m o.d j
  let ys := xs.map (Cell.boost o.d)
  decide (0 < o.m ∧ 0 < o.d ∧ j < k ∧ o.d ∣ z.S ∧ o.m ∣ lows xs ∧
          o.slope z.S ≤ (k-1).factorial ∧ e < o.m*(k-1) ∧
          o ∈ z.jobs ∧ min z.P ((ys.filter (fun x => decide (x.p < k-1) && elsewhere (k-1) o.m j x)).length+1) ≤ o.P ∧
          (o.D = 0 ∨ ((locked k o.m j ys).Nonempty ∧ o.D ≤ charge k o.m j ys))) &&
    (List.range k).all (fun a => decide (Adequate k z o e a
      (bill k a z.w ys (fun x => decide (x.p ≠ 17) && secondMask (k-1) o.m j a x))))

def testTree (k : ℕ) (z : Family) (i : ℕ) : Tree → List Cell → Bool
  | .keep, xs => decide (Adequate k z z.stay 2 i (bill k i z.w xs (fun x => decide (x.p ≠ 17) && innerMask (k-1) i x)))
  | .move o j, xs => moveOK k z i xs o j && moveOK k z i xs o (j+1)
  | .test p b no yes, xs =>
      testTree k z i no (xs.map (refineCell p b false)) &&
      testTree k z i yes (xs.map (refineCell p b true))

variable {k n r c e : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin k} {i : Fin k}

theorem use_site (eq : k = 18) (avoid : Sun18Criterion.Safe r) (spent : o.D ≤ SunTotals.mass (fixed J)) (safe : Safe k z) (jobs : Jobs k z) (hm : 0 < o.m) (hr : 0 < r)
    (lim : o.slope z.S ≤ (k-1).factorial) (near : Close (k-1) n r (o.slope z.S) o.m e)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Adequate k z o e i.val c) (job : o ∈ z.jobs) (size : (active J).card ≤ o.P) :
    SunRelax.Flex18 k n (SunExact.G k) := by
  obtain ⟨_,_,_,count,sq,cube,_⟩ := safe
  have cnt : k.primeCounting' ≤ 7 := by rw [eq];exact (SunTail.census_ok 18).trans (by decide +kernel)
  have ready := upper peak cost cnt sq cube
  have nd := distinct J
  have valid : ∀ t ∈ (fixed J).map Prod.fst, t < k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact all_lt J _ ha
  have length : ((fixed J).map Prod.fst).length ≤ o.P := by
    rw [List.length_map,fixed,List.length_map,Finset.length_toList]
    exact size
  have cert : High k o.m (o.slope z.S) o.P o.l o.q o.D := jobs _ job
  exact Sun18Criterion.chooseHighBlock hr avoid lim (fixed_goods J) (protected_fixed mx) spent ready near
    (Sun18Criterion.highLayout hm enough cert nd valid length)

end SunAdjust18
#print axioms SunAdjust18.use_site
