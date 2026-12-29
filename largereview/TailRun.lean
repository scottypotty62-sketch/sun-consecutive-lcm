import TailGeometry

/-!
# From a scalar path to a list of legal pairs

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The choice of modulus at each selected site uses precisely the
rank condition for that site and the common-divisor hypothesis.
-/

namespace SunTail
open SunLong SunSchedule SunTotals SunNets
set_option maxHeartbeats 700000

variable {k r G s g J z i A T X U V f W₁ W₂ : ℕ}
variable {bs : List ℕ} {D : ℕ → ℕ} {F : Finset ℕ}

def Frame.move (b : Frame k s g J) (r i A X V f W₁ W₂ : ℕ) : Pair :=
  ⟨b.p i,b.q i,X,V,W₁,W₂,available k r (b.p i),available k r (b.q i),
    f,rho X f A,b.reach i,b.stage (i+1) (f*A/X)⟩

theorem Frame.move_ok (b : Frame k s g J) (jp : 0 < J) (hi : i < s+J)
    (leg : Step k s g i A X V f)
    (n₁ : Cover X V W₁ (available k r (b.p i))) (m₁ : X*A ≤ W₁)
    (n₂ : Cover X V W₂ (available k r (b.q i))) (m₂ : X*A ≤ W₂) :
    Legal (b.stage i A) (b.move r i A X V f W₁ W₂) := by
  have xpos := leg.1
  have fp := leg.2.1
  have two : (2:ℚ) ≤ f := by exact_mod_cast fp
  obtain ⟨r₁,r₂⟩ := rho_bounds xpos fp leg.2.2.1
  obtain ⟨d₁,d₂⟩ := b.distances hi
  obtain ⟨a₁,a₂⟩ := b.gaps hi
  obtain ⟨s₁,s₂⟩ := b.shares hi leg
  refine ⟨xpos,two,r₁,r₂,?_,?_,(b.order i hi.le).1,d₁,d₂,b.reaches hi jp leg,
    a₁,a₂,s₁,s₂,n₁,n₂,?_,?_⟩
  · simp only [move,stage]
    exact_mod_cast Nat.div_mul_le_self (f*A) X
  · simp only [move,stage]
    have e : f*A < (f*A/X+1)*X := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
    exact_mod_cast e
  · simp only [move,stage]
    exact_mod_cast m₁
  · simp only [move,stage]
    exact_mod_cast m₂

def Common (k r G : ℕ) (F : Finset ℕ) : Prop :=
  ∀ t : Fin k, t.val ∉ F → G ∣ SunBlock.available r t

theorem Net.apply_site {x : ℕ} (net : Net k G X U V)
    (cm : Common k r G F) (hx : x < k) (fr : x ∉ F)
    (fits : A*U ≤ available k r x) :
    ∃ W : ℕ, Cover X V W (available k r x) ∧ X*A ≤ W := by
  have dv : G ∣ available k r x := by
    rw [avail_eq r ⟨x,hx⟩]
    exact cm ⟨x,hx⟩ fr
  obtain ⟨W,a,d⟩ := net (available k r x) dv (avail_dvd _ hx)
  exact ⟨W,a,d _ fits⟩

structure Work (b : Frame k s g J) (r T i A : ℕ) where
  ms : List Pair
  valid : Valid k T (b.stage i A) ms
  unique : ((ordinary ms).map Slot.site).Nodup
  site : ∀ x ∈ ordinary ms, ∃ n : ℕ, i ≤ n ∧ n < s+J ∧
    (x.site = b.p n ∨ x.site = b.q n) ∧ x.modulus = available k r x.site

theorem Work.after {b : Frame k s g J} (w : Work b r T (i+1) A)
    (x : ℕ) (h : x ∈ (ordinary w.ms).map Slot.site) : b.p i ≠ x ∧ b.q i ≠ x := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,lo,hi,a,_⟩ := w.site v hv
  obtain ⟨pp,pq,qp,qq⟩ := b.apart i j lo hi
  rcases a with eq|eq
  · rw [eq]
    exact ⟨pp,qp⟩
  · rw [eq]
    exact ⟨pq,qq⟩

theorem Scalar.run (cert : Scalar k G T s g J D i A) (jp : 0 < J)
    (cm : Common k r G F) (p : Placement k s g J r G z F D bs)
    (start : i ≤ s+J) : Nonempty (Work p.board r T i A) := by
  induction cert with
  | @done i A cap =>
    obtain ⟨a,b,_⟩ := p.board.within start
    exact ⟨⟨[],⟨cap,a,b⟩,List.nodup_nil,by simp [ordinary]⟩⟩
  | @step i A X U V f room net leg fits _ ih =>
    obtain ⟨w⟩ := ih room
    obtain ⟨ord,lt⟩ := p.board.order i room.le
    obtain ⟨l,_,dl⟩ := p.low i room
    obtain ⟨h,_,dh⟩ := p.high i room
    obtain ⟨W₁,n₁,m₁⟩ := net.apply_site cm (ord.trans lt) l (fits.trans dl)
    obtain ⟨W₂,n₂,m₂⟩ := net.apply_site cm lt h (fits.trans dh)
    let pair := p.board.move r i A X V f W₁ W₂
    refine ⟨⟨pair::w.ms,⟨p.board.move_ok jp room leg n₁ m₁ n₂ m₂,w.valid⟩,?_,?_⟩⟩
    · change (p.board.p i::p.board.q i::(ordinary w.ms).map Slot.site).Nodup
      rw [List.nodup_cons,List.nodup_cons]
      exact ⟨fun mem => (List.mem_cons.mp mem).elim ord.ne (fun t => (w.after _ t).1 rfl),
        fun mem => (w.after _ mem).2 rfl,w.unique⟩
    · intro x hx
      rw [ordinary,List.mem_cons,List.mem_cons] at hx
      rcases hx with rfl|rfl|h
      · exact ⟨i,le_rfl,room,Or.inl rfl,rfl⟩
      · exact ⟨i,le_rfl,room,Or.inr rfl,rfl⟩
      · obtain ⟨n,lo,rest⟩ := w.site x h
        exact ⟨n,by omega,rest⟩

#print axioms SunTail.Scalar.run
end SunTail
