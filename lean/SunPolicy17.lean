import SunChoose17
import SunMass17
import Sun17Weak

/-! # The two schedule types at length 17

Direct use keeps the original safe start. Replacing the block can lose
safety, so the second part uses ordinary schedules with every prime.
-/
namespace SunAdjust17
open Finset SunAdjust SunMiddle SunStart SunTotals SunRelax SunExact SunBlock
open Sun17Criterion (High HighA Weak chooseHighBlock chooseWeakBlock highLayout weakLayout)
open OMA.S_mo_507228_c2
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

def Jobs (z : Family) : Prop :=
  Weak 17 1 z.S 4 63 57 0 ∧ Weak 17 1 z.S 5 68 75 0 ∧
  ∀ j ∈ z.jobs, High 17 j.m (j.slope z.S) j.P j.l j.q j.D

variable {n r c e : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin 17} {i : Fin 17}

theorem stay (safe : Safe 17 z) (jobs : Jobs z) (hr : 0 < r)
    (avoid : Sun17Criterion.Safe r) (near : Close 16 n r z.S 1 1)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Direct 17 z i.val c) :
    sumWithLcm 17 n := by
  obtain ⟨_,_,lim,_,_,_,_,_,size⟩ := safe
  have nd := distinct J
  have valid : ∀ t ∈ (fixed J).map Prod.fst, t < 17 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact all_lt J _ ha
  have ready {x : ℕ} (hx : payment J i ≤ x) :
      Centered 16 (x+1347000) (deviation 16 i.val*x+16*1347000) (fixed J) :=
    upper (u:=1275000) (P:=6) (v:=12000) peak hx (by decide +kernel)
      (by decide) (cheaper hr avoid mx) (by decide) (by decide)
  apply relaxed
  by_cases few : (active J).card ≤ 4
  · have len : ((fixed J).map Prod.fst).length ≤ 4 := by
      rw [List.length_map,fixed,List.length_map,Finset.length_toList]
      exact few
    exact chooseWeakBlock hr avoid lim (fixed_goods J) (protected_fixed mx) (Nat.zero_le _)
      (ready cost) near (jobs.1 (e:=1) (C:=c+1347000) (Z:=deviation 16 i.val*c+16*1347000) (by decide) enough nd valid len)
  · have len : ((fixed J).map Prod.fst).length ≤ 5 := by
      rw [List.length_map,fixed,List.length_map,Finset.length_toList]
      exact count17 J
    have test : okA 17 1 z.S 1 (32768+1347000) (deviation 16 i.val*32768+16*1347000) 68 75 0 := by
      unfold okA deviation
      omega
    exact chooseWeakBlock hr avoid lim (fixed_goods J) (protected_fixed mx) (Nat.zero_le _)
      (ready (SunCost17.spread hr avoid mx few i)) near
      (jobs.2.1 (e:=1) (C:=32768+1347000) (Z:=deviation 16 i.val*32768+16*1347000) (by decide) test nd valid len)

theorem use_site (safe : Safe 17 z) (jobs : Jobs z) (hm : 0 < o.m) (hr : 0 < r)
    (lim : o.slope z.S ≤ (17-1).factorial) (near : Close 16 n r (o.slope z.S) o.m e)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Adequate 17 z o e i.val c) (job : o ∈ z.jobs) (size : (owners J).card ≤ o.P)
    (spent : o.D ≤ mass (rows J)) :
    sumWithLcm 17 n := by
  obtain ⟨_,_,_,_,sq,cube,_⟩ := safe
  have ready := SunCost17.centeredAll (P:=6) peak cost (by decide +kernel) sq cube
  have nd := SunStart.distinct J
  have valid : ∀ t ∈ (rows J).map Prod.fst, t < 17 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact SunStart.all_lt J _ ha
  have len : ((rows J).map Prod.fst).length ≤ o.P := by
    rw [List.length_map,rows,List.length_map,Finset.length_toList]
    exact size
  apply ordinary
  exact chooseHighBlock hr lim (SunStart.fixed_goods J) (protected_rows mx) spent ready near
    (highLayout hm enough (jobs.2.2 _ job) nd valid len)

end SunAdjust17
#print axioms SunAdjust17.stay
#print axioms SunAdjust17.use_site
