import SunRescale

/-!
# Cells of a finite partition by divisibility

A field for p knows that its lower power divides the anchored entry and
its upper test does not. An upper test of zero is always false on a
positive entry. No coverage assumption for a generated tree is trusted.
-/
open SunStart SunMiddle Finset
namespace SunAdjust
set_option maxHeartbeats 1000000

structure Cell where
  p : ℕ
  a : ℕ
  b : ℕ
  u : ℕ

def Cell.good (h : Cell) (k y : ℕ) : Prop :=
  h.p^h.a ≤ k ∧ h.p^h.b ∣ y ∧ ¬h.u ∣ y

def State (k y : ℕ) (xs : List Cell) : Prop :=
  (∀ x ∈ xs, x.good k y) ∧ ∀ p ∈ k.primesBelow, ∃ x ∈ xs, x.p = p

def lows : List Cell → ℕ
  | [] => 1
  | x::xs => Nat.lcm (x.p^x.b) (lows xs)

theorem lows_dvd {k y : ℕ} {xs : List Cell} (live : State k y xs) : lows xs ∣ y := by
  have yes := live.1
  clear live
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    exact Nat.lcm_dvd (yes x List.mem_cons_self).2.1
      (ih (fun w hw => yes w (List.mem_cons_of_mem _ hw)))

def refineCell (p b : ℕ) (on : Bool) (x : Cell) : Cell :=
  if x.p = p then (if on then {x with b := b} else {x with u := p^b}) else x

theorem down {k y : ℕ} {xs : List Cell} (live : State k y xs) (p b : ℕ) (on : Bool)
    (test : on = decide (p^b ∣ y)) : State k y (xs.map (refineCell p b on)) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h,d,n⟩ := live.1 w hw
    unfold refineCell
    split
    next e =>
      subst p
      split
      next t => exact ⟨h,of_decide_eq_true (test.symm.trans t),n⟩
      next t => exact ⟨h,d,fun u => t (test.trans (decide_eq_true u))⟩
    next => exact ⟨h,d,n⟩
  · intro q hq
    obtain ⟨x,hx,e⟩ := live.2 _ hq
    refine ⟨_,List.mem_map_of_mem hx,?_⟩
    unfold refineCell
    split
    · split <;> exact e
    · exact e

def start (ps : List (ℕ × ℕ)) : List Cell :=
  ps.map fun v => ⟨v.1,v.2,0,0⟩

def initTest (k : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  decide ((∀ z ∈ ps, z.1^z.2 ≤ k) ∧ (∀ p ∈ k.primesBelow, p ∈ ps.map Prod.fst))

theorem init_ok {k y : ℕ} {ps : List (ℕ × ℕ)} (hy : 0 < y) (h : initTest k ps = true) :
    State k y (start ps) := by
  unfold initTest at h
  obtain ⟨le,cov⟩ := of_decide_eq_true h
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨le z hz,by simp,by simp [hy.ne']⟩
  · intro p hp
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (cov p hp)
    exact ⟨_,List.mem_map_of_mem hz,e⟩

end SunAdjust
#print axioms SunAdjust.init_ok
#print axioms SunAdjust.down
