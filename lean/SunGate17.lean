import SunRational
import SunPrices
import SunAnchor
import SunActive18
import SunActive17

/-!
# A decision tree for the adaptive scale

Every leaf either keeps the first block or gives a scale, a new anchor
and a bound on the number of occupied positions. A test of divisibility
at an internal node covers both possible answers. The numerical routing
problem is independent of the target integer.
-/

namespace SunAdjust17
open SunAdjust
open SunStart SunMiddle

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

def Safe (k : ℕ) (z : Family) : Prop :=
  3 ≤ k ∧ 0 < z.S ∧ z.S ≤ (k-1).factorial ∧
  6 ≤ z.P ∧ (k-1).factorial < (z.u+1)*(z.u+1) ∧
  (k-1).factorial ≤ z.v*z.v*z.v ∧ (k-1).factorial < 2^z.w ∧
  initTest k z.fields = true ∧ 23592960 ≤ z.S

instance (k : ℕ) (z : Family) : Decidable (Safe k z) := by unfold Safe;infer_instance

def okA (k W T e C Z lam twiceQ D : ℕ) : Prop :=
  100*(C+k+2*1450) + lam*(T-D) ≤ 100*T ∧
  100*(e*T+W*(Z+(k-1)*(k+2*1450))) + W*(100-twiceQ)*(k-1)*(C+k+2*1450) ≤ W*(100-twiceQ)*(k-1)*T

def Adequate (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Prop :=
  let E := min z.u c + 6*z.v
  okA k o.m (o.slope z.S) e (c+E) (deviation (k-1) i*c+(k-1)*E) o.l o.q o.D

def Direct (k : ℕ) (z : Family) (i c : ℕ) : Prop :=
  okA k 1 z.S 1 (c+1347000) (deviation (k-1) i*c+(k-1)*1347000) 63 57 0

instance (k : ℕ) (z : Family) (i c : ℕ) : Decidable (Direct k z i c) := by
  unfold Direct okA
  infer_instance

def mask17 (K i : ℕ) (x : Cell) : Bool :=
  decide (x.p ≠ 13) && firstMask K i x &&
    decide (x.p = 2 → i = 0 ∨ i = 16 → ¬ x.u ∣ 32)

instance (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Decidable (Adequate k z o e i c) := by
  unfold Adequate okA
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
          o ∈ z.jobs ∧ min z.P ((ys.filter (elsewhere (k-1) o.m j)).length+1) ≤ o.P ∧
          (o.D = 0 ∨ ((SunAdjust18.locked k o.m j ys).Nonempty ∧ o.D ≤ SunAdjust18.charge k o.m j ys))) &&
    (List.range k).all (fun a => decide (Adequate k z o e a
      (bill k a z.w ys (secondMask (k-1) o.m j a))))

def testTree (k : ℕ) (z : Family) (i : ℕ) : Tree → List Cell → Bool
  | .keep, xs => decide (Direct k z i (bill k i z.w xs (mask17 (k-1) i)))
  | .move o j, xs => moveOK k z i xs o j
  | .test p b no yes, xs =>
      testTree k z i no (xs.map (refineCell p b false)) &&
      testTree k z i yes (xs.map (refineCell p b true))

def Covered (k : ℕ) (z : Family) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∃ t, testTree k z i t (start z.fields) = true

variable {k : ℕ} {z : Family}
theorem combine {a b c : ℕ} (left : Covered k z a b) (right : Covered k z b c) :
    Covered k z a c := by
  intro i lo hi
  rcases lt_or_ge i b with e|e
  · exact left i lo e
  · exact right i e hi


end SunAdjust17
