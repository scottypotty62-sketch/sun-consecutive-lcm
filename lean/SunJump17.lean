import SunPolicy17
/-!
# From a successful tree to a valid weighted block

For the original block the anchor is its costliest occupied site. For
a changed block there is no control on where that site goes, so the
test runs over every position before it is used on the new maximum.
-/

namespace SunAdjust17
open SunAdjust
open SunStart SunMiddle OMA.S_mo_507228_c2 SunTotals Finset
set_option maxHeartbeats 1200000

variable {n r j : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin (17:ℕ)} {i : Fin (17:ℕ)} {xs : List Cell}

theorem jump (safe : Safe (17:ℕ) z) (jobs : Jobs z) (hn : (17:ℕ).factorial ≤ n)
    (cp : Close ((17:ℕ)-1) n r z.S 1 1) (live : State (17:ℕ) (r+i.val) xs)
    (ok : moveOK (17:ℕ) z i.val xs o j = true) :
    sumWithLcm (17:ℕ) n := by
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hm,hd,hj,scale,div,lim,fit,valid,room,lock⟩,steps⟩ := ok
  have separate := safe
  obtain ⟨hk,ps,_,count,_,_,large,_⟩ := separate
  have dv := dvd_mul_of_dvd_right (div.trans (lows_dvd live)) o.d
  have ps' : 0 < z.S / o.d := Nat.div_pos (Nat.le_of_dvd ps scale) hd
  have cp' : Close ((17:ℕ)-1) n r (o.d*(z.S/o.d)) 1 1 := by rw [Nat.mul_div_cancel' scale]; exact cp
  have eq : (17:ℕ)-1+1 = (17:ℕ) := Nat.sub_add_cancel (by omega)
  have bound : ((17:ℕ)-1+1)*(o.slope z.S) ≤ n := by
    apply (Nat.mul_le_mul_left _ lim).trans
    rw [← Nat.factorial_succ,eq]
    exact hn
  obtain ⟨t,ht,change,near⟩ := rationalBlock (S := z.S / o.d) bound cp' ps' hm dv fit
  let anchor : Fin (17:ℕ) := ⟨j,hj⟩
  obtain ⟨H,mx,pref⟩ := prefer t (against anchor.val) (by omega : 0 < (17:ℕ))
  obtain ⟨a,peak⟩ := peak_exists H hk
  have adjusted := boost_live hd live
  rw [change] at adjusted
  have pay : payment H a ≤ bill (17:ℕ) a.val z.w (xs.map (Cell.boost o.d)) (secondMask ((17:ℕ)-1) o.m j a.val) :=
    price adjusted large fun x hx prime own =>
      second_ok ht hm mx pref prime own (adjusted.1 x hx)
  have few : (owners H).card ≤ o.P :=
    le_trans (le_min ((owner_exact H).trans ((SunTail.census_ok (17:ℕ)).trans count))
      (size_bound (j:=anchor) ht hm mx adjusted)) room
  have spent : o.D ≤ mass (rows H) := by
    rcases lock with zero|⟨nonempty,credit⟩
    · rw [zero];exact Nat.zero_le _
    have partialCost := SunAdjust18.lower (j:=anchor) ht hm mx adjusted nonempty
    have sub : mass (SunAdjust18.fixed H) ≤ mass (rows H) := by
      rw [SunAdjust18.fixed_mass, rows_mass]
      exact sum_le_sum_of_subset (SunAdjust18.part H)
    exact credit.trans (partialCost.trans sub)
  exact use_site safe jobs hm ht lim near mx peak pay
    (steps a.val (List.mem_range.mpr a.isLt)) valid few spent

theorem cover (safe : Safe (17:ℕ) z) (jobs : Jobs z) (hn : (17:ℕ).factorial ≤ n)
    (hr : 0 < r) (avoid : Sun17Criterion.Safe r) (cp : Close ((17:ℕ)-1) n r z.S 1 1)
    (mx : Maxima r J) (pref : Pref r (deviation ((17:ℕ)-1)) J) (peak : Peak J i)
    (live : State (17:ℕ) (r+i.val) xs) {T : Tree} (ok : testTree (17:ℕ) z i.val T xs = true) :
    sumWithLcm (17:ℕ) n := by
  induction T generalizing xs with
  | keep =>
    have h := safe
    obtain ⟨_,_,lim,count,_,_,large,_,job⟩ := h
    have pay : payment J i ≤ bill (17:ℕ) i.val z.w xs (mask17 ((17:ℕ)-1) i.val) :=
      price17 (absent hr avoid mx i) live large fun x hx prime ne own =>
        mask_ok hr mx pref prime ne own (live.1 x hx)
    simp only [testTree,decide_eq_true_eq] at ok
    exact stay safe jobs hr avoid cp mx peak pay ok
  | move o j => exact jump safe jobs hn cp live ok
  | test p b no yes left right =>
    simp only [testTree,Bool.and_eq_true] at ok
    cases h : decide (p^b ∣ r+i.val) with
    | false => exact left (down live p b false h.symm) ok.1
    | true => exact right (down live p b true h.symm) ok.2

theorem adjusted (safe : Safe (17:ℕ) z) (jobs : Jobs z) (checked : Covered (17:ℕ) z 0 (17:ℕ))
    (hn : (17:ℕ).factorial ≤ n) (hr : 0 < r) (avoid : Sun17Criterion.Safe r)
    (cp : Close ((17:ℕ)-1) n r z.S 1 1) : sumWithLcm (17:ℕ) n := by
  have h := safe
  obtain ⟨hk,hs,lim,_,_,_,_,init,_⟩ := h
  obtain ⟨J,mx,pref⟩ := prefer r (deviation ((17:ℕ)-1)) (by omega : 0 < (17:ℕ))
  obtain ⟨i,peak⟩ := peak_exists J hk
  obtain ⟨T,test⟩ := checked i.val (Nat.zero_le _) i.isLt
  exact cover safe jobs hn hr avoid cp mx pref peak (init_ok (Nat.add_pos_left hr _) init) test


theorem full {a b : Family} (ea : a.S = 47185920) (eb : b.S = 23592960)
    (sa : Safe 17 a) (sb : Safe 17 b) (ja : Jobs a) (jb : Jobs b)
    (ca : Covered 17 a 0 17) (cb : Covered 17 b 0 17) : SunExact.ExactAt 17 := by
  apply SunExact.exact_of_tail (by decide)
  intro n hn
  rcases pick hn with ⟨r,hr,avoid,cp⟩ | ⟨r,hr,avoid,cp⟩
  · rw [← ea] at cp
    exact adjusted sa ja ca hn hr avoid cp
  · rw [← eb] at cp
    exact adjusted sb jb cb hn hr avoid cp

end SunAdjust17
#print axioms SunAdjust17.full
