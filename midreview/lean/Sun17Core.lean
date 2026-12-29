import Sun17Build
import Sun17Weak
import SunGood17weak
import SunGood17
import SunRun
import SunStrong17

/-!
# Selecting the terminal support after placement

At a safe start at length 17 exactly one position is a multiple of 13. Use the reduced
four-site profile when that multiple could be in the final two pairs.
Otherwise the full length-17 table applies. Each
table is an explicit hypothesis until checked by the terminal batches.
-/

namespace SunShift17
open SunPack SunFour SunMiddle SunAffine SunBlock SunTotals SunSpacing
set_option maxHeartbeats 2200000

def profile (hit : ℕ) := if hit = 0 then plan17weak else plan17

def cutoff17 (k D₀ hit : ℕ) : ℕ :=
  let z := profile hit
  (z.U-z.L-2)*D₀/(k-1)

def terminal17 (k p D D₀ hit : ℕ) : Endgame :=
  let z := profile hit
  baseline z.d.F (k-1) p D z.L z.U (cutoff17 k D₀ hit)

def Table : Prop := RangeOK plan17weak 256 875 ∧ RangeOK plan17 256 1580

structure Room (k p D D₀ : ℕ) : Prop where
  length : k = 17
  room : p+D+1 ≤ k-1
  start : 2 ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 4
  limit : D ≤ 15

private theorem constants (hit : ℕ) (ran : Table) :
    let z := profile hit
    Good z ∧ RangeOK z (2*z.L) (z.L+z.U+2) ∧
    z.lo ≤ 2 ∧ 15 ≤ z.hi ∧ 15 ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧
    (z.U-z.L-2)*4 ≤ z.budget ∧ z.U ≤ 1450 := by
  unfold profile
  split
  · exact ⟨good17weak,ran.1,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨good17,ran.2,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem certified17 {k p D D₀ : ℕ} (hit : ℕ) (ran : Table) (s : Room k p D D₀) :
    Ready (terminal17 k p D D₀ hit) (k-1) ∧ Local (terminal17 k p D D₀ hit) := by
  let z := profile hit
  let N := cutoff17 k D₀ hit
  obtain ⟨good,table,lo,top,hi,wide,bud,_⟩ := constants hit ran
  have hd : 2 ≤ D := s.start.trans s.ordered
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
  exact SunPack.split good table (by omega : 0<D) (lo.trans hd) (s.limit.trans top)
    (s.limit.trans hi) alo ahi blo bhi size cash h hn hp

def TerminalFree (r p D hit : ℕ) : Prop :=
  ∀ i ∈ four p D, 13 ∣ r+i → hit = 0

private theorem divisibility {k r p D D₀ hit : ℕ} {ts : List Move}
    (s : Room k p D D₀) (endpoints : TerminalFree r p D hit) (free : FreeAt k r ts) :
    ∀ b ∈ slots (terminal17 k p D D₀ hit) ts, b.modulus ∣ modulus k r b.site := by
  have fits : ∀ i ∈ four p D, (profile hit).d.F ∣ modulus k r i := by
    intro i hi
    unfold modulus
    refine dvd_trans ?_ (Nat.dvd_lcm_left _ _)
    rw [s.length]
    split
    · rename_i ei
      rw [endpoints i hi ei]
      decide +kernel
    · unfold profile
      split <;> decide +kernel
  induction ts with
  | nil =>
    intro b hb
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;>
      exact fits _ (by simp [four,terminal17,baseline])
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl|rfl|ht
    · exact x
    · exact y
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht

def StartAt (a : Region) (K S C Z W e minPaid : ℕ) : Prop :=
  a.cap = S-minPaid ∧ Start {a with cap := S} K S C Z W e

def Prepared (k S W e C Z r minPaid : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ hit : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal17 k p D D₀ hit
    Room k p D D₀ ∧ TerminalFree r p D hit ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    FreeAt k r ts ∧ StartAt a (k-1) S (Sun17Criterion.fullMass k C) (Sun17Criterion.fullSkew k Z) W e minPaid ∧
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
    (end₁ : T ≤ 2*1450) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ Sun17Criterion.fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+Sun17Criterion.fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+Sun17Criterion.fullSkew k Z := by
  unfold Sun17Criterion.fullMass Sun17Criterion.fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

theorem realize {k S W e C Z minPaid : ℕ} {paid : List ℕ}
    (ran : Table)
    (layout : ∀ r : ℕ, Sun17Criterion.Safe r → Prepared k S W e C Z r minPaid paid) :
    Sun17Criterion.WeakLayout k S W e C Z minPaid paid := by
  intro n r fixed eq hr safe small already guarded spent center near
  subst paid
  obtain ⟨p,D,D₀,hit,us,a,ts,space,ends,perm,free,start,plan⟩ := layout r safe
  let f := terminal17 k p D D₀ hit
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨ready,table⟩ := certified17 hit ran space
  obtain ⟨tb,yb⟩ := baselineBounds ready
  obtain ⟨m,z₁,z₂⟩ := center
  have limit : f.T ≤ 2*1450 :=
    tb.trans (Nat.mul_le_mul_left _ (constants hit ran).2.2.2.2.2.2.2)
  have budget := addBudget m z₁ z₂ ub vb limit yb
  obtain ⟨R,B,hInside,hM,hZ⟩ := initialResidual start.2 near budget.1 budget.2.1 budget.2.2
  have inside : Inside a R B := by
    refine ⟨hInside.1,?_,hInside.2.2⟩
    rw [start.1]
    omega
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  refine build17 (R := R) (B := B) (f := f) (fixed++ones us) hr safe ready table plan
    inside ?_ ?_ (divisibility space ends free) ?_ (hm.trans_le small) ?_
  · rw [List.map_append,onesSites]
    exact perm
  · intro i x h
    rcases List.mem_append.mp h with h|h
    · exact already i x h
    · obtain ⟨u,_,eq⟩ := List.mem_map.mp h
      have : x=1 := (Prod.mk.inj eq).2.symm
      rw [this]
      exact ⟨by decide,one_dvd _⟩
  · intro z zp zk zn
    obtain ⟨i,hi,x,hx,dvd⟩ := guarded z zp zk zn
    exact ⟨i,hi,x,List.mem_append_left _ hx,dvd⟩
  · rw [hm,(plus fixed (ones us)).2,Nat.add_assoc (moment fixed)]
    rw [extras,(plus _ _).2] at hZ
    exact hZ

#print axioms certified17
#print axioms realize
end SunShift17

/-!
# Locating the only potentially restricted ordinary move

Zero selects the smaller terminal support. A positive hit h selects
the weaker profile at ordinary move h−1 instead. The proof uses only
distinctness of every selected site and the start condition.
-/

namespace SunShift17
open SunSpacing

def Marked (w hit : ℕ) : ℕ → List Pair → Prop
  | _, [] => True
  | j, x::xs => ((x.p=w ∨ x.q=w) ↔ hit=j+1) ∧ Marked w hit (j+1) xs

private theorem unmarked {w hit j : ℕ} {xs : List Pair} (miss : w ∉ sites xs) (before : hit ≤ j) :
    Marked w hit j xs := by
  induction xs generalizing j with
  | nil => trivial
  | cons x xs ih =>
    simp only [sites,List.mem_cons,not_or] at miss
    exact ⟨⟨fun h => (h.elim (fun v => miss.1 v.symm) (fun v => miss.2.1 v.symm)).elim,by omega⟩,
      ih (j:=j+1) miss.2.2 (by omega)⟩

private theorem select (w j : ℕ) {xs : List Pair} {us : List ℕ}
    (nd : (sites xs ++ us).Nodup) :
    ∃ hit, (hit = 0 ∨ j < hit) ∧ hit ≤ j+xs.length ∧ Marked w hit j xs ∧ (w ∈ us → hit = 0) := by
  induction xs generalizing j with
  | nil => exact ⟨0,Or.inl rfl,by omega,by trivial,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [sites,List.cons_append,List.nodup_cons] at nd
    by_cases h : x.p=w ∨ x.q=w
    · have fresh : w ∉ sites xs ++ us := by
        rcases h with e|e
        · rw [← e]
          exact fun h => nd.1 (List.mem_cons_of_mem _ h)
        · rw [← e]
          exact nd.2.1
      exact ⟨j+1,Or.inr (by omega),by simp only [List.length_cons];omega,⟨⟨fun _ => rfl,fun _ => h⟩,unmarked
        (fun h => fresh (List.mem_append_left _ h)) le_rfl⟩,
        fun h => (fresh (List.mem_append_right _ h)).elim⟩
    obtain ⟨hit,early,n,marked,rest⟩ := ih (j+1) nd.2.2
    exact ⟨hit,by omega,by simp only [List.length_cons];omega,⟨⟨fun hx => (h hx).elim,by omega⟩,marked⟩,rest⟩

theorem weakSite {r i : ℕ} (safe : Sun17Criterion.Safe r)
    (hi : i < 17) (dv : 13 ∣ r+i) : i = 13-r%13 := by
  exact Sun17Criterion.unique safe hi dv

theorem mark {r p D : ℕ} {xs : List Pair}
    (safe : Sun17Criterion.Safe r)
    (nd : (sites xs ++ four p D).Nodup)
    (bounds : ∀ i ∈ four p D, i < 17) :
    ∃ hit, hit ≤ xs.length ∧ Marked (13-r%13) hit 0 xs ∧ TerminalFree r p D hit := by
  obtain ⟨hit,_,n,marked,rest⟩ := select (13-r%13) 0 nd
  refine ⟨hit,by omega,marked,?_⟩
  intro i hi dv
  exact rest (weakSite safe (bounds i hi) dv ▸ hi)

#print axioms mark
end SunShift17

/-!
# Site profiles at length 17

A step containing the multiple of 13 uses the weaker profile. Its
site modulus drops the factor 13 except where the start condition
rules out the multiple. Full-strength steps do not contain it.
-/

namespace SunShift17
open SunAffine SunProfile
set_option maxHeartbeats 1600000

def target17 (k : ℕ) (weak : Bool) (i : ℕ) : ℕ :=
  Nat.lcm (if weak = true ∧ 4 ≤ i ∧ i ≤ 12 then SunExact.G k / 13 else SunExact.G k)
    (i.factorial * (k-1-i).factorial)

theorem target_dvd {k r i : ℕ} {weak : Bool} (hk : k=17) (safe : Sun17Criterion.Safe r)
    (within : i < k) (marked : 13 ∣ r+i → weak=true) :
    target17 k weak i ∣ SunShift17.modulus k r i := by
  unfold target17 SunShift17.modulus
  apply Nat.lcm_dvd _ (Nat.dvd_lcm_right _ _)
  refine dvd_trans ?_ (Nat.dvd_lcm_left _ _)
  by_cases h : 13 ∣ r+i
  · have eq := weakSite safe (by omega : i < 17) h
    have neq : 4 ≤ i ∧ i ≤ 12 := by unfold Sun17Criterion.Safe at safe;omega
    simp only [if_pos (And.intro (marked h) neq),if_pos h,dvd_refl]
  · rw [if_neg h]
    split
    · rw [hk]
      decide +kernel
    · exact dvd_refl _

structure Grids where
  weak : Grid
  full : Grid

def pick (ps : Grids) (weak : Bool) : Grid := if weak then ps.weak else ps.full

def Field17 (k : ℕ) (weak : Bool) (p : Grid) : Prop :=
  ∀ i, i < k → Denominators (change p (target17 k weak i))

def Cert (k : ℕ) (ps : Grids) : Prop := ∀ weak, Field17 k weak (pick ps weak)

def supported17 (k : ℕ) (weak : Bool) (p : Grid) (qs : List Grid) : Bool :=
  qs.all (conforms p) && (List.range k).all fun i =>
    qs.any fun q => decide (q.F ∣ target17 k weak i)

private theorem good_ratio {p q : Grid} {i j n : ℕ} (h : dominates p q i n = true)
    (lo : i ≤ j) (hi : j ≤ i+n) : ratio p j ≤ ratio q j := by
  induction n with
  | zero =>
    have e : j=i := by omega
    rw [e]
    rw [dominates] at h
    exact of_decide_eq_true h
  | succ n ih =>
    rw [dominates] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = i+n+1
    · rw [e]
      exact of_decide_eq_true a
    · exact ih b (by omega)

theorem shared17 {k : ℕ} {weak : Bool} {p : Grid} {qs : List Grid} (cert : Certified qs)
    (ok : supported17 k weak p qs = true) : Field17 k weak p := by
  simp only [supported17,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  intro i h j lo hi z l u
  obtain ⟨q,hq,dv⟩ := ok.2 i (List.mem_range.mpr h)
  have cover := ok.1 q hq
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at cover
  change p.bottom ≤ j at lo
  change j ≤ p.top at hi
  obtain ⟨d,pos,div,le,bound⟩ := cert q hq j (cover.1.1.trans lo) (hi.trans cover.1.2) z l u
  have rel : (ratio p j : ℚ) ≤ ratio q j := by
    exact_mod_cast good_ratio cover.2 lo (by omega)
  have gap := mul_le_mul_of_nonneg_right rel (sub_nonneg.mpr le)
  refine ⟨d,pos,div.trans dv,le,?_⟩
  change (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d
  linarith only [gap,bound]

private theorem checks_change (p : Grid) (F i n : ℕ) (a b h : ℚ) :
    checks (change p F) a b h i n = checks p a b h i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checks,checks,ih]
    rfl

private theorem good_change {p : Grid} {a b l h : ℚ} (F : ℕ) (ok : Good p a b l h) :
    Good (change p F) a b l h := by
  obtain ⟨i,j,e⟩ := ok
  refine ⟨i,j,?_⟩
  unfold test at *
  rw [checks_change]
  exact e

theorem supply17 {k : ℕ} {weak : Bool} {p : Grid} {m : Step} {s : Site} (field : Field17 k weak p)
    (i : s.i < k) (F : s.F=target17 k weak s.i)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) : Net m s :=
  net (field s.i i) (good_change _ ok) hb (by rw [F]; exact dvd_refl _)


#print axioms shared17
#print axioms supply17
end SunShift17

/-! One step using the profile selected for its rank. -/

namespace SunShift17
open SunSpacing SunAffine SunGeo
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

def site17 (k : ℕ) (weak : Bool) (i : ℕ) (r : Row) : Site :=
  ⟨i,target17 k weak i,r.lo,r.hi⟩

def make17 (k : ℕ) (weak : Bool) (x y : SunSpacing.Pair) (r : Row) (h : Head) : Move :=
  ⟨⟨site17 k weak x.p r,site17 k weak x.q r,(frame h y).low,(frame h y).high,r.δ*r.E,r.a,r.b⟩,
    r.E,distance h y r.δ,h.minimum,h.cap⟩

/-!
For either of the outer two pairs, meeting the multiple of 13 forces
one endpoint to lie in the interval [4,12]. At rank zero the pair
therefore has width at most 12. The next pair has width at least
14−P, and both its endpoints lie strictly inside the old pair.
The largest one-sided displacement is consequently at most P−3.
At rank one the width is at most 11 and the next width at least g.
-/
def Push17 (z : Pattern) (j : ℕ) (weak : Bool) (r : ℚ) : Prop :=
  Push z j r ∨ (weak = true ∧ z.k = 17 ∧ z.s = 2 ∧ 0 ≤ r ∧
    ((j = 0 ∧ ((z.P-3 : ℕ) : ℚ) ≤ r*(14-z.P : ℕ)) ∨
     (j = 1 ∧ ((11-z.g : ℕ) : ℚ) ≤ r*z.g)))

def Short (weak : Bool) (x : SunSpacing.Pair) : Prop :=
  weak = true → (4 ≤ x.p ∧ x.p ≤ 12) ∨ (4 ≤ x.q ∧ x.q ≤ 12)

theorem shift17 {z : Pattern} {j : ℕ} {weak : Bool} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (hit : Short weak x)
    (push : Push17 z j weak r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  rcases push with old|⟨yes,k,s,pos,amount⟩
  · exact shift hx rel old
  have narrow := hit yes
  have outer : j < z.s := by rcases amount with h | h <;> omega
  rw [SunGeo.Directed,if_pos outer] at rel
  obtain ⟨hy,left,right⟩ := rel
  unfold Zone at hx hy
  rcases amount with ⟨hj,v⟩|⟨hj,v⟩
  · have span : ((14-z.P : ℕ) : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : 14-z.P+y.p ≤ y.q)
    have a := v.trans (mul_le_mul_of_nonneg_left span pos)
    constructor
    · refine le_trans ?_ a
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.p ≤ z.P-3+x.p)
    · refine le_trans ?_ a
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.P-3+y.q)
  · have span : (z.g : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+y.p ≤ y.q)
    have a := v.trans (mul_le_mul_of_nonneg_left span pos)
    constructor
    · refine le_trans ?_ a
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.p ≤ 11-z.g+x.p)
    · refine le_trans ?_ a
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ 11-z.g+y.q)

#print axioms shift17

theorem reach17 {weak : Bool} {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (hit : Short weak x) (push : Push17 z j weak (δ*(1-2*h.trim)-h.trim)) :
    (frame h y).low-x.p ≤ distance h y δ ∧ (x.q : ℚ)-(frame h y).high ≤ distance h y δ := by
  obtain ⟨a,b⟩ := shift17 hx rel hit push
  dsimp [distance,frame]
  unfold w at *
  constructor
  · linarith only [a]
  · linarith only [b]

theorem range17 {weak : Bool} {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (dd : 0 ≤ δ) (hit : Short weak x) (push : Push17 z j weak (δ*(1-2*h.trim)-h.trim))
    {i : ℕ} (li : x.p ≤ i) (ui : i ≤ x.q) :
    max ((frame h y).low-i) 0 + max ((i : ℚ)-(frame h y).high) 0 ≤ distance h y δ := by
  have ord := (frame_bounds (ordered hx rel) pos size).2.1
  obtain ⟨a,b⟩ := reach17 hx rel hit push
  exact separation ord (mul_nonneg dd (sub_nonneg.mpr ord))
    (le_trans (sub_le_sub_left (by exact_mod_cast li : (x.p : ℚ) ≤ i) _) a)
    (le_trans (sub_le_sub_right (by exact_mod_cast ui : (i : ℚ) ≤ x.q) _) b)


def Quant17 (weak : Bool) (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Prop :=
  0 ≤ r.h.minimum ∧ r.h.minimum ≤ r.h.cap ∧ 0 ≤ r.h.trim ∧ 2*r.h.trim ≤ 1 ∧
  0 ≤ r.δ ∧ 0 ≤ r.E ∧ 0 ≤ r.a ∧ 0 ≤ r.b ∧
  0 ≤ r.t ∧ r.t ≤ 1 ∧ 1 ≤ r.lo ∧
  r.lo ≤ 1+r.t*r.h.minimum-r.c*(r.δ*r.E) ∧
  (if j < z.s then 1+(1-r.t)*r.h.cap ≤ r.hi else 1+(r.h.cap : ℚ) ≤ r.hi) ∧
  0 ≤ h.trim ∧ 2*h.trim ≤ 1 ∧
  h.minimum ≤ r.δ*r.E ∧ r.δ*r.E+r.E < h.cap+1 ∧
  r.a*(r.h.cap+2-r.δ*r.E)+2*r.b ≤ r.E ∧
  Accept z j r.h.trim r.t ∧
  Limit z j r.c ∧
  Push17 z j weak (r.δ*(1-2*h.trim)-h.trim)

instance (weak : Bool) (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Decidable (Quant17 weak z j r h) := by
  unfold Quant17 Accept Limit Push17 Push
  infer_instance

def rowTest17 (weak : Bool) (z : Pattern) (p : SunProfile.Grid) (j : ℕ) (r : Row) (h : Head) : Bool :=
  decide (Quant17 weak z j r h) && SunProfile.test p r.a r.b r.lo r.hi r.first r.last


theorem row17 {weak : Bool} {z : Pattern} {p : SunProfile.Grid} {j : ℕ}
    {x y : SunSpacing.Pair} {r : Row} {h : Head}
    (cert : Field17 z.k weak p) (hs : 1 ≤ z.s)
    (hx : Zone z j x) (rel : Directed z j x y) (hit : Short weak x) (checked : rowTest17 weak z p j r h = true) :
    Legal (incoming z j r.h x) (make17 z.k weak x y r h) := by
  rw [rowTest17] at checked
  obtain ⟨test,net⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨mass,cap,trim,half,d,e,a,b,t,small,one,low,large,q,u,under,over,err,
    accept,limit,push⟩ := of_decide_eq_true test
  obtain ⟨order,left,right⟩ := shares hs hx trim half t small accept
  obtain ⟨first,ord,_⟩ := frame_bounds (ordered hx rel) q u
  obtain ⟨l,g⟩ := retention hx rel limit q u
  have pos := mul_nonneg d e
  have guard : Guard (incoming z j r.h x) (make17 z.k weak x y r h).step r.t r.c := by
    refine ⟨mass,cap,order,width_pos hx.1,t,small,pos,left,right,ord,l,g,one,one,low,low,?_⟩
    split at large
    next outer =>
      obtain ⟨lb,ub⟩ := exterior hx rel outer q u
      exact .inr ⟨lb,ub,large,large⟩
    · exact .inl ⟨large,large⟩
  have dx := range17 hx rel q u d hit push (i := x.p) le_rfl hx.1.le
  have dy := range17 hx rel q u d hit push (i := x.q) hx.1.le le_rfl
  have bound : distance h y r.δ*r.E =
      ((frame h y).high-(frame h y).low)*(r.δ*r.E) := by
    unfold distance
    ring
  have within : x.p < z.k ∧ x.q < z.k := by unfold Zone at hx; omega
  have lower : (0 : ℚ) ≤ r.lo := le_trans zero_le_one one
  have suitable : SunProfile.Good p r.a r.b r.lo r.hi := ⟨_,_,net⟩
  refine ⟨⟨lower,lower,a,b,mul_nonneg d (sub_nonneg.mpr ord),dx,dy,err,bound.le⟩,
    guard.endpoints le_rfl ord,guard.endpoints ord le_rfl,?_,?_,pos,
    le_trans (Nat.cast_nonneg _) first,under,over⟩
  · exact supply17 cert within.1 rfl suitable b
  · exact supply17 cert within.2 rfl suitable b

#print axioms row17
end SunShift17

/-!
# Schedules with one possibly restricted site

For each possible location of the multiple of 13 the numerical
certificate supplies a route with the same spacing geometry. A route
may stop early, leaving any unused positions at coefficient one.
-/

namespace SunShift17
open SunSpacing SunAffine SunRouting SunMiddle SunGeo
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000

def head17 (z : Pattern) (hit : ℕ) : List Row → Head
  | [] => ⟨cutoff17 z.k z.D₀ hit,0,0⟩
  | r::_ => r.h

def sweep17 (z : Pattern) (ps : Grids) (hit : ℕ) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest17 (decide (hit=j+1)) z (pick ps (decide (hit=j+1))) j r (head17 z hit rs) &&
      sweep17 z ps hit (j+1) rs

def admissible (z : Pattern) : Prop :=
  1 ≤ z.s ∧ Strong17 z ∧ z.D₀ ≤ 4

instance (z : Pattern) : Decidable (admissible z) := by
  unfold admissible
  infer_instance

private theorem available {w hit j r k : ℕ} {x : SunSpacing.Pair}
    (hk : k=17) (safe : Sun17Criterion.Safe r) (hw : w = 13-r%13)
    (xk : x.p < k ∧ x.q < k) (yes : (x.p=w ∨ x.q=w) ↔ hit=j+1)
    (y : SunSpacing.Pair) (row : Row) (tail : Head) :
    let m := make17 k (decide (hit=j+1)) x y row tail
    Fit k r m.step.x ∧ Fit k r m.step.y := by
  constructor
  · apply target_dvd hk safe xk.1
    intro h
    exact decide_eq_true (yes.mp (.inl ((weakSite safe (by omega : x.p<17) h).trans hw.symm)))
  · apply target_dvd hk safe xk.2
    intro h
    exact decide_eq_true (yes.mp (.inr ((weakSite safe (by omega : x.q<17) h).trans hw.symm)))

private theorem short {R hit j : ℕ} {x : SunSpacing.Pair} (safe : Sun17Criterion.Safe R)
    (marked : (x.p=13-R%13 ∨ x.q=13-R%13) ↔ hit=j+1) :
    Short (decide (hit=j+1)) x := by
  intro yes
  have claim := marked.mpr (of_decide_eq_true yes)
  unfold Sun17Criterion.Safe at safe
  omega

private theorem steps {z : Pattern} {ps : Grids} {u D j R hit : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : Cert z.k ps) (hs : 1 ≤ z.s) (hk : z.k = 17)
    (safe : Sun17Criterion.Safe R) (marked : Marked (13-R%13) hit j (x::xs))
    (ok : sweep17 z ps hit j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal17 z.k u D z.D₀ hit) (incoming z j r.h x) ms ∧
      FreeAt z.k R ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction rs generalizing j x xs r with
  | nil =>
    rw [sweep17] at ok
    have hx := seq.1
    have leg := row17 (cert _) hs hx (endStep hx (by simpa using ends)) (short safe marked.1) (Bool.and_eq_true_iff.mp ok).1
    let m := make17 z.k (decide (hit=j+1)) x x r (head17 z hit [])
    refine ⟨[m],⟨leg,le_rfl,?_⟩,?_,?_⟩
    · change (frame (head17 z hit []) x).high ≤ (z.k-1 : ℕ)
      simp only [head17,frame,zero_mul,sub_zero]
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)
    · intro b h
      rw [List.mem_singleton] at h
      subst b
      have xk : x.p < z.k ∧ x.q < z.k := by unfold Zone at hx;omega
      exact available (j:=j) hk safe rfl xk marked.1 x r (head17 z hit [])
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | cons v vs ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      rw [sweep17] at ok
      obtain ⟨test,passed⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hx,links,tail⟩ := seq
      obtain ⟨ms,valid,free,sub⟩ := ih marked.2 passed tail (by simpa using length)
        (by simp only [List.length_cons] at ends;omega)
      have leg := row17 (cert _) hs hx (follow tail.1 (links y List.mem_cons_self)) (short safe marked.1) test
      let m := make17 z.k (decide (hit=j+1)) x y r v.h
      have eq : m.dest = incoming z (j+1) v.h y := by
        dsimp [incoming]
        rfl
      refine ⟨m::ms,⟨leg,by rw [eq];exact valid⟩,?_,?_⟩
      · intro b h
        rcases List.mem_cons.mp h with rfl|ht
        · have xk : x.p < z.k ∧ x.q < z.k := by unfold Zone at hx;omega
          exact available (j:=j) hk safe rfl xk marked.1 y r v.h
        · exact free _ ht
      · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

def starts (S lam twiceQ : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(lam : ℚ)*S/100 ∧
    h.trim=(twiceQ : ℚ)/200 ∧ twiceQ ≤ 100

instance (S lam twiceQ : ℕ) (h : Head) : Decidable (starts S lam twiceQ h) := by
  unfold starts
  infer_instance

def region (k S lam twiceQ : ℕ) : Region :=
  let L := (twiceQ : ℚ)*(k-1 : ℕ)/200
  ⟨(lam : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

private theorem budget {k m S e C Z lam twiceQ M : ℕ} (hm : 0 < m)
    (q : twiceQ ≤ 100) (h : Sun17Criterion.HighA k m S e C Z lam twiceQ M) :
    StartAt (region k (S-M) lam twiceQ) (k-1) S C Z m e M := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(lam : ℚ)*(S-M : ℕ) ≤ 100*S := by exact_mod_cast h.1
  have q' : (twiceQ : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-twiceQ : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-twiceQ : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨rfl,hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]


def checked (z : Pattern) (ps : Grids) (S l q hit : ℕ) (xs : List Row) : Bool :=
  (decide (z.s < xs.length ∧ xs.length ≤ z.s+z.J) &&
  sweep17 z ps hit 0 xs) && decide (starts S l q (head17 z hit xs))

def tests (z : Pattern) (ps : Grids) (S l q : ℕ) (cases : List (List Row)) : Bool :=
  (List.range (z.s+z.J+1)).all fun hit =>
    checked z ps S l q hit (cases[hit]?.getD [])

theorem lower {k m S P lam twiceQ M : ℕ} {z : Pattern} {cases : List (List Row)} {ps : Grids}
    (ran : Table) (hk : z.k=k) (hc : P ≤ z.P) (cert : Cert k ps)
    (ok : admissible z) (alltests : tests z ps (S-M) lam twiceQ cases = true) :
    Sun17Criterion.Weak k m S P lam twiceQ M := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize ran
  intro R safe
  obtain ⟨s,enough,stopD⟩ := ok
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := strong17 enough nd bd (few.trans hc)
  have spaceOK : Room z.k u D z.D₀ := ⟨enough.1,room,enough.2.2.1,lo,stopD,hi⟩
  have fresh0 : (sites ys ++ four u D).Nodup := (List.nodup_append.mp all.1).2.1
  have fb : ∀ i ∈ four u D, i < 17 := by
    intro i hi
    have mem := all.2 i (List.mem_append_right _ (List.mem_append_right _ hi))
    rw [enough.1] at mem
    exact Finset.mem_range.mp mem
  obtain ⟨hit,n,marked,ends⟩ := mark safe fresh0 fb
  unfold tests at alltests
  have entry : ∃ xs, checked z ps (S-M) lam twiceQ hit xs = true :=
    ⟨cases[hit]?.getD [], List.all_eq_true.mp alltests hit (List.mem_range.mpr (by omega))⟩
  obtain ⟨xs,pass⟩ := entry
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨more,length⟩,actual⟩,start⟩ := pass
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u:=u) (D:=D) cert s enough.1 safe marked actual seq
        (by omega) (by omega)
      let f := terminal17 z.k u D z.D₀ hit
      let flex := (slots f ms).map (fun t => t.site)
      have parts : flex.Sublist (sites (x::ys) ++ four u D) := by
        rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
        exact sub.append_right _
      have picked := parts.append_left paid
      have fresh : (paid++flex).Nodup := all.1.sublist picked
      have good : ∀ i ∈ paid++flex, i < z.k :=
        fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
      let us := SunFill.vacant z.k (paid++flex)
      have perm : (paid++us++flex).Perm (List.range z.k) := by
        apply List.Perm.trans (List.perm_append_comm.append_right flex)
        rw [List.append_assoc]
        exact SunFill.complete fresh good
      refine ⟨u,D,z.D₀,hit,us,incoming z 0 r.h x,ms,spaceOK,ends,perm,free,?_,valid⟩
      obtain ⟨c,v,t,hq⟩ := show starts (S-M) lam twiceQ r.h from start
      have frameEq : incoming z 0 r.h x = region z.k (S-M) lam twiceQ := by
        dsimp [incoming,frame,w,region]
        simp only [c,v,t,zero_add,sub_zero]
        ring_nf
      rw [frameEq]
      exact budget hm hq h

#print axioms lower
end SunShift17
