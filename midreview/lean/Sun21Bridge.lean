import Sun21Criterion

/-!
# Length 21 uses the smaller terminal support

This extension keeps the checked 23–49 modules unchanged. It reuses the
kernel proof of all four-site totals at the smaller support. At length 21 the terminal modulus is smaller by a factor of two.
The total is at most 1789, and every divisor of the old modulus up to
this cutoff remains a divisor after removing that factor. The remaining argument is the same accounting
of owner, baseline and unused-site budgets as in the general construction.
-/

namespace SunAt21
open SunPack SunFour SunTerminal SunMiddle SunAffine SunBlock SunTotals
set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

def terminal21 (k p D D₀ : ℕ) : Endgame :=
  let z := forLength k
  baseline (SunExact.G k) (k-1) p D z.L z.U (cutoff k D₀)

private theorem finiteTransfer :
    (List.range 1790).all (fun i => decide (i ∣ (forLength 21).d.F → i ∣ SunExact.G 21)) = true :=
  by decide +kernel

theorem transfer {k d : ℕ} (hk : k=21) (small : d ≤ 1789)
    (dvd : d ∣ (forLength k).d.F) : d ∣ SunExact.G k := by
  subst k
  have t := List.all_eq_true.mp finiteTransfer d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true t dvd

structure Room (k p D D₀ : ℕ) : Prop where
  length : k = 21
  room : p+D+1 ≤ k-1
  start : (forLength k).lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 10
  limit : D ≤ (forLength k).hi

private theorem constants (k : ℕ) :
    let z := forLength k
    Good z ∧ RangeOK z (2*z.L) (z.L+z.U+2) ∧
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*10 ≤ z.budget := by
  unfold forLength
  split
  · exact ⟨good23,checked23,by decide,by decide,by decide,by decide⟩
  · exact ⟨good32,checked32,by decide,by decide,by decide,by decide⟩

theorem certified21 {k p D D₀ : ℕ} (s : Room k p D D₀) :
    Ready (terminal21 k p D D₀) (k-1) ∧ Local (terminal21 k p D D₀) := by
  let z := forLength k
  let N := cutoff k D₀
  obtain ⟨good,ran,lo,hi,wide,bud⟩ := constants k
  have hd : 2 ≤ D := lo.trans (s.start.trans s.ordered)
  have limit : (k-1)*N ≤ (z.U-z.L-2)*D₀ := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have cost : (k-1)*N ≤ z.budget :=
    limit.trans ((Nat.mul_le_mul_left _ s.bound).trans bud)
  have cut : (z.L+2)*D+(k-1)*N ≤ z.U*D := by
    have t := limit.trans (Nat.mul_le_mul_left _ s.ordered)
    have eq : (z.L+2)*D+(z.U-z.L-2)*D = z.U*D := by
      rw [← Nat.add_mul,show z.L+2+(z.U-z.L-2)=z.U by change z.L+2 ≤ z.U at wide; omega]
    exact (Nat.add_le_add_left t _).trans eq.le
  refine ⟨ready hd s.room cut,?_⟩
  intro a b alo ahi blo bhi total h hn hp
  have env := envelope (F := z.d.F) (U := z.U) (L := z.L) (N := N) hd s.room
  have scaled : (a+b)*D < (2*z.L+4)*D+(k-1)*N :=
    (Nat.mul_le_mul_right D total).trans_lt env
  have size : a+b ≤ z.L+z.U+1 := by
    by_contra! bad
    have e := Nat.mul_le_mul_right D (show z.L+z.U+2 ≤ a+b by omega)
    linarith only [e,scaled,cut]
  have cash : (a+b-(2*z.L+4))*D ≤ z.budget := by
    rw [Nat.sub_mul]
    omega
  have span : z.L+z.U+1 ≤ 1789 := by
    unfold z
    rw [s.length]
    decide +kernel
  have bound := size.trans span
  obtain ⟨u,x,v,y,du,dx,dv,dy,mass,mo⟩ := SunPack.split good ran
    (by omega : 0<D) (s.start.trans s.ordered) s.limit
    (s.limit.trans hi) alo ahi blo bhi size cash h hn hp
  exact ⟨u,x,v,y,⟨du.1,transfer s.length (by omega) du.2⟩,
    ⟨dx.1,transfer s.length (by omega) dx.2⟩,⟨dv.1,transfer s.length (by omega) dv.2⟩,
    ⟨dy.1,transfer s.length (by omega) dy.2⟩,mass,mo⟩

private theorem divisibility {k p D D₀ : ℕ} {ts : List Move}
    (_s : Room k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal21 k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal21 k p D D₀).F ∣ SunExact.G k := dvd_refl _
  induction ts with
  | nil =>
    intro b hb i _
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> exact f.trans (Nat.dvd_lcm_left _ _)
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb i eq
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · exact x i eq
    · exact y i eq
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht i eq

def Prepared (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal21 k p D D₀
    Room k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (fullMass k C) (fullSkew k Z) W e ∧
    Valid (k-1) f a ts

private theorem plus (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons u xs ih =>
    obtain ⟨i,x⟩ := u
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

private theorem ordinary {xs : List Row} {K : ℕ}
    (ok : ∀ r ∈ xs, r.1 ≤ K ∧ r.2 ≤ 1) :
    mass xs ≤ xs.length ∧ moment xs ≤ K*mass xs := by
  induction xs with
  | nil => simp [mass,moment]
  | cons r xs ih =>
    obtain ⟨i,x⟩ := r
    have li : i ≤ K := (ok _ List.mem_cons_self).1
    have lx : x ≤ 1 := (ok _ List.mem_cons_self).2
    obtain ⟨m,b⟩ := ih (fun r h => ok r (List.mem_cons_of_mem _ h))
    simp only [mass,moment,List.length_cons,Nat.mul_add]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_right _ li) b⟩

private theorem baseFacts (f : Endgame) (ts : List Move) :
    (base (slots f ts)).map Prod.fst = (slots f ts).map Slot.site ∧
    ∀ r ∈ base (slots f ts), r.2 ≤ 1 := by
  induction ts with
  | nil => simp [slots,base]
  | cons t ts ih =>
    refine ⟨by simp [slots,base,ih.1],?_⟩
    intro r hr
    simp only [slots,base,List.mem_cons] at hr
    rcases hr with rfl|rfl|h
    · exact le_rfl
    · exact le_rfl
    · exact ih.2 r h

private theorem onesSites (us : List ℕ) : (ones us).map Prod.fst = us := by
  simp [ones,List.map_map,Function.comp_def]

private theorem extraBounds {k : ℕ} {paid us : List ℕ} {f : Endgame} {ts : List Move}
    (perm : (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k)) :
    mass (extras us f ts) ≤ k ∧ moment (extras us f ts) ≤ (k-1)*mass (extras us f ts) := by
  have p : (paid ++ (extras us f ts).map Prod.fst).Perm (List.range k) := by
    rw [extras,List.map_append,onesSites,(baseFacts f ts).1,← List.append_assoc]
    exact perm
  have l := p.length_eq
  simp only [List.length_append,List.length_map,List.length_range] at l
  have ok : ∀ r ∈ extras us f ts, r.1 ≤ k-1 ∧ r.2 ≤ 1 := by
    intro r hr
    have rm := p.mem_iff.mp (List.mem_append_right paid (List.mem_map.mpr ⟨r,hr,rfl⟩))
    have h : r.1 < k := List.mem_range.mp rm
    refine ⟨by omega,?_⟩
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    · exact (baseFacts f ts).2 r h
  obtain ⟨m,b⟩ := ordinary ok
  exact ⟨m.trans (by omega),b⟩

private theorem addBudget {k C Z u v T Y m j : ℕ}
    (paid : m ≤ C) (b₁ : 2*j ≤ (k-1)*m+Z) (b₂ : (k-1)*m ≤ 2*j+Z)
    (base₁ : u ≤ k) (base₂ : v ≤ (k-1)*u)
    (end₁ : T ≤ 2*(forLength k).U) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+fullSkew k Z := by
  unfold fullMass fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

theorem realize {k S W e C Z : ℕ} {paid : List ℕ}
    (layout : Prepared k S W e C Z paid) : Layout21 k S W e C Z paid := by
  intro n r fixed eq hr small already guarded center near
  subst paid
  obtain ⟨p,D,D₀,us,a,ts,space,perm,free,start,plan⟩ := layout
  let f := terminal21 k p D D₀
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨tb,yb⟩ := baselineBounds (certified21 space).1
  obtain ⟨m,z₁,z₂⟩ := center
  have budget := addBudget m z₁ z₂ ub vb tb yb
  obtain ⟨R,B,inside,hM,hZ⟩ := initialResidual start near budget.1 budget.2.1 budget.2.2
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  obtain ⟨ready,table⟩ := certified21 space
  refine build (R := R) (B := B) (f := f) (fixed++ones us) hr ready table plan
    inside ?_ ?_ (divisibility space free) ?_ (hm.trans_le small) ?_
  · rw [List.map_append,onesSites]
    exact perm
  · intro i x h
    rcases List.mem_append.mp h with h|h
    · exact already i x h
    · obtain ⟨u,_,eq⟩ := List.mem_map.mp h
      have : x=1 := (Prod.mk.inj eq).2.symm
      rw [this]
      exact ⟨by decide,one_dvd _⟩
  · intro z zp zk
    obtain ⟨i,hi,x,hx,dvd⟩ := guarded z zp zk
    exact ⟨i,hi,x,List.mem_append_left _ hx,dvd⟩
  · rw [hm,(plus fixed (ones us)).2,Nat.add_assoc (moment fixed)]
    rw [extras,(plus _ _).2] at hZ
    exact hZ

#print axioms transfer
#print axioms certified21
#print axioms realize
end SunAt21
