import SunOwned
import Mathlib.Tactic.IntervalCases

/-!
# Reducing lengths 33–49 to layouts indexed by finite data

For a fixed length the remaining obligation consists of layouts and
ordinary affine steps for each denominator and list of occupied sites.
It makes no reference to the unbounded target sum n or the start r.
-/

namespace SunMiddle
open SunBlock SunAffine SunTotals
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

structure Setup where
  w : ℕ
  h : ℕ
  slope : ℕ

def parameters : ℕ → Setup
  | 33 => ⟨10,13,15014775206948111986214786760⟩
  | 34 => ⟨8,13,249982018733650063155907657080⟩
  | 35 => ⟨8,13,5380019050649186934748687502160⟩
  | 36 => ⟨8,14,119570244774960141901158638425200⟩
  | 37 => ⟨7,14,1860438484984485069620360006697780⟩
  | 38 => ⟨7,14,52803590858561153336099903488975260⟩
  | 39 => ⟨7,15,925658844776901828789710196232077360⟩
  | 40 => ⟨7,15,31849089348781421522029269077090130240⟩
  | 41 => ⟨9,17,200240691134253409472777452584628776000⟩
  | 42 => ⟨7,16,7750342547326785766803811670971659056220⟩
  | 43 => ⟨7,17,151799541467864180305670048581344919706820⟩
  | 44 => ⟨7,17,5757597134080684441213031550716969738712900⟩
  | 45 => ⟨7,18,71117294550960204308744101544877888761907960⟩
  | 46 => ⟨7,18,2822219103305360027438676499493142781116607140⟩
  | 47 => ⟨8,19,51841835070689630579454738907372597863935522040⟩
  | 48 => ⟨7,19,2903203006032326981962671480757501807324463393700⟩
  | 49 => ⟨7,20,13131616942702928597364261267291832133974004906340⟩
  | _ => ⟨0,0,0⟩

def Applicable (k : ℕ) (z : Setup) : Prop :=
  1 ≤ z.w ∧ 0 < z.slope ∧ (Finset.Icc 1 z.w).lcm id ∣ z.slope ∧
  z.slope ≤ (k-1).factorial ∧ (z.w+1)*(2*z.h)+64 < (z.w+1)*k ∧ k-1-z.h < 32

theorem validParameters {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) :
    Applicable k (parameters k) := by
  unfold Applicable
  interval_cases k <;> decide +kernel

def UpperTables (k : ℕ) : Prop :=
  let z := parameters k
  ∀ q : ℕ, 1 ≤ q → q ≤ z.w →
  ∀ paid : List ℕ, paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ k.primeCounting' →
  Layout k (z.slope/q) 1 1 (ownerMass k z.h) (ownerMoment k z.h) paid

theorem upper {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) (tables : UpperTables k) :
    SunExact.BlockAt k := by
  intro n hn
  obtain ⟨hw,ps,div,lim,window,unique⟩ := validParameters lo hi
  obtain ⟨q,r,paid,ql,qu,hr,left,right,nd,all,count,fixed,guard,center⟩ :=
    initialOwners lo hn hw ps div lim window unique
  have good (i : ℕ) (h : i ∈ paid.map Prod.fst) : i < k := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact all x hx
  have plan := tables q ql qu (paid.map Prod.fst) nd good (by simpa only [List.length_map] using count)
  exact chooseBlock hr ((Nat.div_le_self _ _).trans lim) fixed guard center
    (closeOfNearest hr left right) plan

#print axioms SunMiddle.validParameters
#print axioms SunMiddle.upper
end SunMiddle
