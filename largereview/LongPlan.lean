import LongGeometry

/-!
# A terminating legal plan

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Use the two stocks of sites until the terminal test succeeds. A
strict power budget controls the number of steps independently of
the target and of the actual choices made in rounding.
-/

namespace SunLong
open Finset SunSchedule SunTotals

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {k l A r : ℕ} {F P Q : Finset ℕ}

def ordinary : List Pair → List Slot
  | [] => []
  | b::bs => ⟨b.p,b.D₁,1⟩ :: ⟨b.q,b.D₂,1⟩ :: ordinary bs

theorem layout_split (d : Reserved k l F) (ms : List Pair) :
    layout (common k) (radix l) d.z d.ds ms =
      ordinary ms ++ digitSlots k l d.z d.ds := by
  induction ms with
  | nil => rfl
  | cons b bs ih => simp only [layout,ordinary,ih,List.cons_append]

theorem Scale.nonterminal (h : Scale k l) (g : Net k l)
    (live : ¬2*k*A+2 ≤ period k l) : 1000*g.V ≤ A := by
  have a := h.hk
  have b := h.time_lower (g.order.trans g.upper)
  by_contra small
  have e : A+1 ≤ 1000*g.V := by omega
  have h₁ := Nat.mul_le_mul_left (2*k) e
  rw [Nat.mul_add,Nat.mul_one,show 2*k*(1000*g.V) = 2000*k*g.V by ring] at h₁
  omega

theorem Scale.shrunk (h : Scale k l) (A : ℕ) :
    nextCap (precision l) A * delay l ≤ A ∧ nextCap (precision l) A ≤ A := by
  have lo := h.shrink.1
  have e : nextCap (precision l) A * precision l ≤ 128*A := Nat.div_mul_le_self ..
  have reduced : nextCap (precision l) A * delay l ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    rw [Nat.mul_left_comm,lo]
    exact e
  have pos : 1 ≤ delay l := Nat.pow_pos (by decide)
  exact ⟨reduced,(Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ pos).trans reduced)⟩

/-- The output still remembers which end supplied each nonreserved site. -/
structure Chosen (k l r A : ℕ) (P Q : Finset ℕ) where
  ms : List Pair
  valid : Valid k (period k l) (region k A) ms
  unique : ((ordinary ms).map Slot.site).Nodup
  used : ∀ z ∈ ordinary ms, (z.site ∈ P ∨ z.site ∈ Q) ∧
    z.modulus = available k r z.site

theorem Sides.separate {d : Reserved k l F} (s : Sides r d P Q) (hk : 0 < k)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ Q) :
    p < q ∧ p ∉ Q ∧ q ∉ P := by
  have a := (s.low p hp).2
  have b := (s.high q hq).2
  exact ⟨by omega,fun h => by have c := (s.high p h).2; omega,
    fun h => by have c := (s.low q h).2; omega⟩

theorem Chosen.avoids {p q : ℕ} (m : Chosen k l r A (P.erase p) (Q.erase q))
    (left : p ∉ Q) (right : q ∉ P) (i : ℕ) (hi : i ∈ (ordinary m.ms).map Slot.site) :
    i ≠ p ∧ i ≠ q := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  rcases (m.used z hz).1 with he|he
  · obtain ⟨a,b⟩ := mem_erase.mp he
    exact ⟨a,fun e => right (e ▸ b)⟩
  · obtain ⟨a,b⟩ := mem_erase.mp he
    exact ⟨fun e => left (e ▸ b),a⟩

theorem Scale.run (h : Scale k l) (g : Net k l) {d : Reserved k l F}
    (n : ℕ) (pcount : n ≤ P.card) (qcount : n ≤ Q.card) (s : Sides r d P Q)
    (starMax : A ≤ star k l) (budget : A < delay l ^ n) :
    Nonempty (Chosen k l r A P Q) := by
  have large := h.hk
  have enough := h.shrink.2
  induction n generalizing P Q A with
  | zero =>
    have z : A = 0 := by rw [pow_zero] at budget; omega
    have stop : 2*k*A+2 ≤ period k l := by
      by_contra live
      have av := h.nonterminal g live
      have lo := g.lower
      omega
    exact ⟨⟨[],terminal stop,List.nodup_nil,by simp [ordinary]⟩⟩
  | succ n ih =>
    by_cases stop : 2*k*A+2 ≤ period k l
    · exact ⟨⟨[],terminal stop,List.nodup_nil,by simp [ordinary]⟩⟩
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨sep,left,right⟩ := s.separate (by omega) hp hq
    obtain ⟨⟨pk,_,_,cheapP⟩,pl⟩ := s.low p hp
    obtain ⟨⟨qk,_,_,cheapQ⟩,qr⟩ := s.high q hq
    obtain ⟨W₁,net₁,w₁⟩ := h.site g pk cheapP starMax
    obtain ⟨W₂,net₂,w₂⟩ := h.site g qk cheapQ starMax
    let b := pairAt k A p q (precision l) g.V W₁ W₂ (available k r p) (available k r q)
    have step : Legal (region k A) b :=
      legal (by omega) enough g.lower (h.nonterminal g stop) pl qr qk net₁ net₂ w₁ w₂
    obtain ⟨div,small⟩ := h.shrunk A
    rw [pow_succ] at budget
    have smaller := Nat.lt_of_mul_lt_mul_right (div.trans_lt budget)
    obtain ⟨m⟩ := ih (P:=P.erase p) (Q:=Q.erase q)
      (by rw [card_erase_of_mem hp]; omega) (by rw [card_erase_of_mem hq]; omega)
      (s.reduce p q) (small.trans starMax) smaller
    refine ⟨⟨b::m.ms,⟨step,m.valid⟩,?_,?_⟩⟩
    · change (p::q::(ordinary m.ms).map Slot.site).Nodup
      rw [List.nodup_cons,List.nodup_cons]
      have skip := m.avoids left right
      exact ⟨fun e => (List.mem_cons.mp e).elim sep.ne (fun e => (skip _ e).1 rfl),
        fun e => (skip _ e).2 rfl,m.unique⟩
    · intro z hz
      rw [ordinary,List.mem_cons,List.mem_cons] at hz
      rcases hz with rfl|rfl|mem
      · exact ⟨Or.inl hp,rfl⟩
      · exact ⟨Or.inr hq,rfl⟩
      · obtain ⟨u,v⟩ := m.used z mem
        exact ⟨u.imp mem_of_mem_erase mem_of_mem_erase,v⟩

#print axioms SunLong.Scale.run
end SunLong
