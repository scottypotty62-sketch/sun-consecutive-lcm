import LongPlan

/-!
# Assembling the digit and descent layouts

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The terminal witness records distinct slots all disjoint from the
protected sites, their admissible moduli and the total baseline cost.
-/

namespace SunLong

open Finset SunDigits SunSchedule SunTotals
set_option maxHeartbeats 700000

variable {k l A r T G z j P : ℕ} {ds : List Digit}

theorem digit_cost (rd : Ready k G z j P ds) :
    mass (base (digitsAt G z j P ds)) + 3*P ≤ 3*(width ds*z*P) := by
  induction ds generalizing P with
  | nil =>
    have lo := Nat.mul_le_mul_right P (show 2 ≤ z from rd.1)
    simp only [digitsAt,base,mass,width,Nat.one_mul]
    omega
  | cons u ds ih =>
    obtain ⟨b,i⟩ := u
    obtain ⟨hb,_,_,tail⟩ := rd
    have lo := Nat.mul_le_mul_right P hb
    have cost := ih tail
    simp only [digitsAt,base,mass,width]
    rw [show b*width ds*z*P = width ds*z*(b*P) by ring]
    omega

theorem digits_common (v : Slot) (hv : v ∈ digitsAt G z j P ds) : v.modulus = G := by
  induction ds generalizing P with
  | nil =>
    simp only [digitsAt,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> rfl
  | cons u ds ih =>
    obtain ⟨b,i⟩ := u
    rw [digitsAt,List.mem_cons,List.mem_cons] at hv
    rcases hv with rfl|rfl|a
    · rfl
    · rfl
    · exact ih a

theorem layout_cost (rd : Ready k G z j 1 ds) (per : T = width ds*z) (ms : List Pair) :
    mass (base (layout G z j ds ms)) ≤ (layout G z j ds ms).length + 3*T := by
  induction ms with
  | nil =>
    have c := digit_cost rd
    rw [Nat.mul_one,← per] at c
    rw [layout]
    omega
  | cons b bs ih =>
    simp only [layout,base,mass,List.length_cons]
    omega

/-- All remaining structural input for the block theorem at this length. -/
structure ReadyPlan (k l r A : ℕ) (fixed : List Row) where
  z : ℕ
  ds : List Digit
  ms : List Pair
  ready : Ready k (common k) (radix l) z 1 ds
  size : period k l = width ds * radix l
  valid : Valid k (period k l) (region k A) ms
  fresh : (fixed.map Prod.fst ++
    (layout (common k) (radix l) z ds ms).map Slot.site).Nodup
  bound : ∀ i ∈ fixed.map Prod.fst ++ (layout (common k) (radix l) z ds ms).map Slot.site,
    i < k
  flex : ∀ s ∈ layout (common k) (radix l) z ds ms, ∀ i : Fin k, i.val = s.site →
    s.modulus ∣ SunBlock.available r i

theorem Scale.plan (h : Scale k l) (hr : 0 < r) (fixed : List Row)
    (unique : (fixed.map Prod.fst).Nodup)
    (bound : ∀ x ∈ fixed, x.1 < k) (size : 25*fixed.length ≤ 4*k) (ha : A ≤ star k l) :
    Nonempty (ReadyPlan k l r A fixed) := by
  let F := (fixed.map Prod.fst).toFinset
  have card : 25*F.card ≤ 4*k := by
    have a := List.toFinset_card_le (fixed.map Prod.fst)
    rw [List.length_map] at a
    exact (Nat.mul_le_mul_left _ a).trans size
  obtain ⟨d⟩ := h.has_reserved F card
  obtain ⟨u,v,uc,vc,sides⟩ := h.has_sides hr card d
  obtain ⟨g⟩ := h.has_net
  obtain ⟨m⟩ := h.run g (reserve k) uc vc sides ha (ha.trans_lt h.start_small)
  have good (i : ℕ) (mem : i ∈ (ordinary m.ms).map Slot.site) : Safe r d i := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    rcases (m.used x hx).1 with a|a
    · exact (sides.low _ a).1
    · exact (sides.high _ a).1
  have usable (i : ℕ) (mem : i ∈ (layout (common k) (radix l) d.z d.ds m.ms).map Slot.site) :
      i < k ∧ i ∉ F := by
    rw [layout_split d,List.map_append,List.mem_append] at mem
    rcases mem with a|a
    · exact ⟨(good i a).1,(good i a).2.1⟩
    · exact d.free _ a
  refine ⟨⟨d.z,d.ds,m.ms,d.ready,d.size,m.valid,?_,?_,?_⟩⟩
  · refine List.nodup_append.mpr ⟨unique,?_,?_⟩
    · rw [layout_split d,List.map_append]
      refine List.nodup_append.mpr ⟨m.unique,d.unique,?_⟩
      intro i hi j hj eq
      subst j
      exact (good _ hi).2.2.1 hj
    · intro i hi j hj eq
      subst j
      exact (usable _ hj).2 (List.mem_toFinset.mpr hi)
  · intro i mem
    rcases List.mem_append.mp mem with a|a
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
      exact bound x hx
    · exact (usable _ a).1
  · intro s hs i eq
    rw [layout_split d,List.mem_append] at hs
    rcases hs with a|a
    · rw [(m.used _ a).2,← eq,avail_eq]
    · rw [digits_common s a]
      exact common_dvd r i

#print axioms SunLong.Scale.plan
#print axioms SunLong.layout_cost
end SunLong
