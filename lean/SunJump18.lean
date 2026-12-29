import SunPolicy18
/-!
# From a successful tree to a valid weighted block

For the original block the anchor is its costliest occupied site. For
a changed block there is no control on where that site goes, so the
test runs over every position before it is used on the new maximum.
-/

namespace SunAdjust18
open SunAdjust
open SunStart SunMiddle
set_option maxHeartbeats 1200000

variable {k n r j : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin k} {i : Fin k} {xs : List Cell}

theorem jump (len : k = 18) (safe : Safe k z) (jobs : Jobs k z) (hn : k.factorial ≤ n)
    (cp : Close (k-1) n r z.S 1 2) (live : State k (r+i.val) xs)
    (ok : moveOK k z i.val xs o j = true) :
    SunRelax.Flex18 k n (SunExact.G k) ∨
    ∃ t, 0 < t ∧ o.d*(r+i.val) = o.m*(t+j) ∧ ¬ Sun18Criterion.Safe t := by
  subst k
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hm,hd,hj,scale,div,lim,fit,valid,room,lock⟩,steps⟩ := ok
  have separate := safe
  obtain ⟨hk,ps,_,count,_,_,large,_⟩ := separate
  have dv := dvd_mul_of_dvd_right (div.trans (lows_dvd live)) o.d
  have ps' : 0 < z.S / o.d := Nat.div_pos (Nat.le_of_dvd ps scale) hd
  have cp' : Close ((18:ℕ)-1) n r (o.d*(z.S/o.d)) 1 2 := by rw [Nat.mul_div_cancel' scale]; exact cp
  have eq : (18:ℕ)-1+1 = (18:ℕ) := Nat.sub_add_cancel (by omega)
  have bound : ((18:ℕ)-1+1)*(o.slope z.S) ≤ n := by
    apply (Nat.mul_le_mul_left _ lim).trans
    rw [← Nat.factorial_succ,eq]
    exact hn
  obtain ⟨t,ht,change,near⟩ := SunAdjust18.rationalBlock (S := z.S / o.d) bound cp' ps' hm dv fit
  by_cases good : Sun18Criterion.Safe t
  case neg => exact Or.inr ⟨t,ht,change,good⟩
  left
  let anchor : Fin (18:ℕ) := ⟨j,hj⟩
  obtain ⟨H,mx,pref⟩ := prefer t (against anchor.val) (by omega : 0 < (18:ℕ))
  obtain ⟨a,peak⟩ := peak_exists H hk
  have adjusted := boost_live hd live
  rw [change] at adjusted
  have pay : payment H a ≤ bill (18:ℕ) a.val z.w (xs.map (Cell.boost o.d)) (fun x => decide (x.p ≠ 17) && secondMask ((18:ℕ)-1) o.m j a.val x) :=
    price18 (absent ht good.1 mx a) adjusted large fun x hx prime ne own => by
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact And.intro ne <| second_ok ht hm mx pref prime own (adjusted.1 x hx)
  have room' : (active H).card ≤ o.P :=
    le_trans (le_min ((count18 H).trans count)
      (few (j:=anchor) ht hm mx adjusted)) room
  have spend : o.D ≤ SunTotals.mass (fixed H) := by
    rcases lock with h|⟨non,bound'⟩
    · rw [h];exact Nat.zero_le _
    exact bound'.trans (lower (j:=anchor) ht hm mx adjusted non)
  exact use_site rfl good spend safe jobs hm ht lim near mx peak pay
    (steps a.val (List.mem_range.mpr a.isLt)) valid room'

theorem cover (len : k = 18) (avoid : Sun18Criterion.Safe r) (safe : Safe k z) (jobs : Jobs k z) (hn : k.factorial ≤ n)
    (hr : 0 < r) (cp : Close (k-1) n r z.S 1 2)
    (mx : Maxima r J) (pref : Pref r (deviation (k-1)) J) (peak : Peak J i)
    (live : State k (r+i.val) xs) {T : Tree} (ok : testTree k z i.val T xs = true) :
    SunRelax.Flex18 k n (SunExact.G k) := by
  induction T generalizing xs with
  | keep =>
    have h := safe
    obtain ⟨_,_,lim,count,_,_,large,_,job⟩ := h
    have pay : payment J i ≤ bill k i.val z.w xs (fun x => decide (x.p ≠ 17) && innerMask (k-1) i.val x) :=
      price18 (by subst k;exact absent hr avoid.1 mx i) live large fun x hx prime ne own => by
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨ne,inner_ok hr mx pref prime own (live.1 x hx)⟩
    simp only [testTree,decide_eq_true_eq] at ok
    exact use_site (o := z.stay) len avoid (Nat.zero_le _) safe jobs (by decide : 0 < 1) hr
      (by simpa [Family.stay, Choice.slope] using lim)
      (by simpa [Family.stay, Choice.slope] using cp) mx peak pay ok job
      (by subst k;exact (count18 J).trans count)
  | move o j =>
    simp only [testTree,Bool.and_eq_true] at ok
    rcases jump len safe jobs hn cp live ok.1 with yes|⟨t,_,ht,bad⟩
    · exact yes
    rcases jump len safe jobs hn cp live ok.2 with yes|⟨v,_,hv,bad'⟩
    · exact yes
    have pos : 0 < o.m := by
      have h := ok.1
      simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1.1
    have h := Nat.eq_of_mul_eq_mul_left pos (ht.symm.trans hv)
    have et : t = v+1 := by omega
    exact False.elim (bad (et.symm ▸ (adjacent v).resolve_left bad'))
  | test p b no yes left right =>
    simp only [testTree,Bool.and_eq_true] at ok
    cases h : decide (p^b ∣ r+i.val) with
    | false => exact left (down live p b false h.symm) ok.1
    | true => exact right (down live p b true h.symm) ok.2

def run (k : ℕ) (z : Family) : ℕ → List Tree → Bool
  | _, [] => true
  | a, T::ts => testTree k z a T (start z.fields) && run k z (a+1) ts

def Covered (k : ℕ) (z : Family) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∃ t, testTree k z i t (start z.fields) = true

theorem run_ok {a : ℕ} {ts : List Tree} (h : run k z a ts = true) :
    Covered k z a (a+ts.length) := by
  induction ts generalizing a with
  | nil =>
    intro i hi low
    rw [List.length_nil] at low
    omega
  | cons t ts ih =>
    simp only [run,Bool.and_eq_true] at h
    intro i hi low
    rw [List.length_cons] at low
    rcases hi.eq_or_lt with rfl|more
    · exact ⟨t,h.1⟩
    · exact ih h.2 i more (by omega)

theorem combine {a b c : ℕ} (left : Covered k z a b) (right : Covered k z b c) :
    Covered k z a c := by
  intro i lo hi
  rcases lt_or_ge i b with e|e
  · exact left i lo e
  · exact right i e hi

theorem adjusted (safe : Safe 18 z) (jobs : Jobs 18 z) (checked : Covered 18 z 0 18) :
    SunRelax.FlexibleAt := by
  intro n hn
  have h := safe
  obtain ⟨hk,hs,lim,_,_,_,_,init,_⟩ := h
  have bound : 18*z.S ≤ n := (Nat.mul_le_mul_left 18 lim).trans
    ((by decide : 18*(18-1).factorial ≤ (18:ℕ).factorial).trans hn)
  obtain ⟨r,hr,avoid,cp⟩ := beginSafe bound hs
  obtain ⟨J,mx,pref⟩ := prefer r (deviation (18-1)) (by decide : 0 < 18)
  obtain ⟨i,peak⟩ := peak_exists J hk
  obtain ⟨T,test⟩ := checked i.val (Nat.zero_le _) i.isLt
  exact cover rfl avoid safe jobs hn hr cp mx pref peak (init_ok (Nat.add_pos_left hr _) init) test

end SunAdjust18
#print axioms SunAdjust18.adjusted
