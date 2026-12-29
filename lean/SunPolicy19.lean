import SunRational
import SunPrices
import SunAnchor
import Sun19Criterion

/-!
# A decision tree for the adaptive scale

Every leaf either keeps the first block or gives a scale, a new anchor
and a bound on the number of occupied positions. A test of divisibility
at an internal node covers both possible answers. The numerical routing
problem is independent of the target integer.
-/

namespace SunAdjust19
open SunAdjust
open SunStart SunMiddle Sun19Criterion
set_option maxHeartbeats 1200000

structure Choice where
  m : ℕ
  d : ℕ
  P : ℕ
  l : ℕ
  q : ℕ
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

def Family.stay (z : Family) : Choice := ⟨1,1,z.P,z.baseL,z.baseQ⟩

def Jobs (k : ℕ) (z : Family) : Prop :=
  ∀ j ∈ z.jobs, Local k j.m (j.slope z.S) j.P j.l j.q

def Safe (k : ℕ) (z : Family) : Prop :=
  3 ≤ k ∧ 0 < z.S ∧ z.S ≤ (k-1).factorial ∧
  SunTail.census k ≤ z.P ∧ (k-1).factorial < (z.u+1)*(z.u+1) ∧
  (k-1).factorial ≤ z.v*z.v*z.v ∧ (k-1).factorial < 2^z.w ∧
  initTest k z.fields = true ∧ z.stay ∈ z.jobs

instance (k : ℕ) (z : Family) : Decidable (Safe k z) := by unfold Safe;infer_instance

def Adequate (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Prop :=
  let E := z.u+z.P*z.v
  A k o.m (o.slope z.S) e (Sun19Criterion.fullMass k (c+E)) (Sun19Criterion.fullSkew k (deviation (k-1) i*c+(k-1)*E)) o.l o.q

instance (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Decidable (Adequate k z o e i c) := by
  unfold Adequate A
  dsimp only
  infer_instance

inductive Tree
  | keep
  | move (o : Choice) (j : ℕ)
  | test (p b : ℕ) (no yes : Tree)

def moveOK (k : ℕ) (z : Family) (i : ℕ) (xs : List Cell) (o : Choice) (j : ℕ) : Bool :=
  let e := shiftCost (k-1) i o.m o.d j
  let ys := xs.map (Cell.boost o.d)
  decide (0 < o.m ∧ 0 < o.d ∧ j < k ∧ o.d ∣ z.S ∧ o.m ∣ lows xs ∧
          o.slope z.S ≤ (k-1).factorial ∧ e < o.m*(k-1) ∧
          o ∈ z.jobs ∧ min z.P ((ys.filter (elsewhere (k-1) o.m j)).length+1) ≤ o.P) &&
    (List.range k).all (fun a => decide (Adequate k z o e a
      (bill k a z.w ys (secondMask (k-1) o.m j a))))

def testTree (k : ℕ) (z : Family) (i : ℕ) : Tree → List Cell → Bool
  | .keep, xs => decide (Adequate k z z.stay 1 i (bill k i z.w xs (innerMask (k-1) i)))
  | .move o j, xs => moveOK k z i xs o j
  | .test p b no yes, xs =>
      testTree k z i no (xs.map (refineCell p b false)) &&
      testTree k z i yes (xs.map (refineCell p b true))

variable {k n r c e : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin k} {i : Fin k}

theorem use_site (safe : Safe k z) (jobs : Jobs k z) (hm : 0 < o.m) (hr : 0 < r)
    (lim : o.slope z.S ≤ (k-1).factorial) (near : Close (k-1) n r (o.slope z.S) o.m e)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Adequate k z o e i.val c) (job : o ∈ z.jobs) (size : (owners J).card ≤ o.P) :
    SunBlock.Block k n (SunExact.G k) := by
  obtain ⟨_,_,_,count,sq,cube,_⟩ := safe
  have cnt := (SunTail.census_ok k).trans count
  have ready := center peak cost cnt sq cube
  have nd := distinct J
  have valid : ∀ t ∈ (rows J).map Prod.fst, t < k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact all_lt J _ ha
  have length : ((rows J).map Prod.fst).length ≤ o.P := by
    rw [List.length_map,rows,List.length_map,Finset.length_toList]
    exact size
  have cert : Local k o.m (o.slope z.S) o.P o.l o.q := jobs _ job
  exact chooseBlock19 hr lim (fixed_goods J) (protected_rows mx) ready near
    (Sun19Criterion.layout hm enough cert nd valid length)

end SunAdjust19
#print axioms SunAdjust19.use_site
