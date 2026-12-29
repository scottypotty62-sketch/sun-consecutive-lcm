import SunPrices
import SunAnchor
import Sun20Criterion

/-!
# A decision tree for the adaptive scale

Every leaf either keeps the first block or gives a scale, a new anchor
and a bound on the number of occupied positions. A test of divisibility
at an internal node covers both possible answers. The numerical routing
problem is independent of the target integer.
-/

namespace SunAdjust20
open SunAdjust
open SunStart SunMiddle Sun20Criterion
set_option maxHeartbeats 1200000

structure Family where
  S : ℕ
  P : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  fields : List (ℕ × ℕ)
  jobs : List (ℕ × ℕ)

def Jobs (k : ℕ) (z : Family) : Prop :=
  ∀ j ∈ z.jobs, Local k j.1 (j.1*z.S) j.2

def Safe (k : ℕ) (z : Family) : Prop :=
  3 ≤ k ∧ 0 < z.S ∧ z.S ≤ (k-1).factorial ∧
  SunTail.census k ≤ z.P ∧ (k-1).factorial < (z.u+1)*(z.u+1) ∧
  (k-1).factorial ≤ z.v*z.v*z.v ∧ (k-1).factorial < 2^z.w ∧
  initTest k z.fields = true ∧ (1,z.P) ∈ z.jobs

instance (k : ℕ) (z : Family) : Decidable (Safe k z) := by unfold Safe;infer_instance

def Adequate (k : ℕ) (z : Family) (m e i c : ℕ) : Prop :=
  let E := z.u+z.P*z.v
  A k m (m*z.S) e (Sun20Criterion.fullMass k (c+E)) (Sun20Criterion.fullSkew k (deviation (k-1) i*c+(k-1)*E))

instance (k : ℕ) (z : Family) (m e i c : ℕ) : Decidable (Adequate k z m e i c) := by
  unfold Adequate A
  dsimp only
  infer_instance

inductive Tree
  | keep
  | move (m j P : ℕ)
  | test (p b : ℕ) (no yes : Tree)

def moveOK (k : ℕ) (z : Family) (i : ℕ) (xs : List Cell) (m j P : ℕ) : Bool :=
  let e := err (k-1) i m j
  decide (0 < m ∧ j < k ∧ m ∣ lows xs ∧ m*z.S ≤ (k-1).factorial ∧ e < m*(k-1) ∧
          (m,P) ∈ z.jobs ∧ min z.P ((xs.filter (elsewhere (k-1) m j)).length+1) ≤ P) &&
    (List.range k).all (fun a => decide (Adequate k z m e a
      (bill k a z.w xs (secondMask (k-1) m j a))))

def testTree (k : ℕ) (z : Family) (i : ℕ) : Tree → List Cell → Bool
  | .keep, xs => decide (Adequate k z 1 1 i (bill k i z.w xs (innerMask (k-1) i)))
  | .move m j P, xs => moveOK k z i xs m j P
  | .test p b no yes, xs =>
      testTree k z i no (xs.map (refineCell p b false)) &&
      testTree k z i yes (xs.map (refineCell p b true))

variable {k n m r P c e : ℕ} {z : Family} {J : ℕ → Fin k} {i : Fin k}

theorem use_site (safe : Safe k z) (jobs : Jobs k z) (hm : 0 < m) (hr : 0 < r)
    (lim : m*z.S ≤ (k-1).factorial) (near : Close (k-1) n r (m*z.S) m e)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Adequate k z m e i.val c) (job : (m,P) ∈ z.jobs) (size : (owners J).card ≤ P) :
    SunBlock.Block k n (SunExact.G k) := by
  obtain ⟨_,_,_,count,sq,cube,_⟩ := safe
  have cnt := (SunTail.census_ok k).trans count
  have ready := center peak cost cnt sq cube
  have nd := distinct J
  have valid : ∀ t ∈ (rows J).map Prod.fst, t < k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact all_lt J _ ha
  have length : ((rows J).map Prod.fst).length ≤ P := by
    rw [List.length_map,rows,List.length_map,Finset.length_toList]
    exact size
  have cert : Local k m (m*z.S) P := jobs _ job
  exact chooseBlock20 hr lim (fixed_goods J) (protected_rows mx) ready near
    (Sun20Criterion.layout hm enough cert nd valid length)

end SunAdjust20
#print axioms SunAdjust20.use_site
