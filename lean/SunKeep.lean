import SunSheet

/-!
# Keeping the weighted witnesses for the submitted H4 condition

This is the construction of SunTail.finish, stopped at the block.
The same numerical test implies this stronger statement. No other
conditions are imposed on the 251 sheets.
-/
namespace SunTail
open SunLong SunSchedule SunTotals SunStart
set_option maxHeartbeats 1400000

def FinishBlocks : Prop :=
  ∀ {k ell L s g J z S : ℕ} {bs : List ℕ} {D : ℕ → ℕ},
    50 ≤ k → 2^ell ≤ k → k < 2^(ell+1) →
    100*L ≤ 39*k → 0 < s → 0 < g → 0 < J →
    bs.length+1+k.primeCounting'+2*s ≤ k/2 →
    2*J+g-1+k.primeCounting'+2*s+2*(bs.length+1) ≤ k →
    Radices k (SunExact.G k) z 1 bs →
    0 < S → (Finset.Icc 1 31).lcm id ∣ S → S ≤ (k-1).factorial →
    992*(k+3*(bs.prod*z)+SunLong.charge k ell+k.primeCounting'*Nat.sqrt ((k-1).factorial)) ≤ S →
    (∀ {r : ℕ}, 0 < r → ∀ H : ℕ → Fin k, SunStart.Maxima r H →
      Enough k L s r (SunStart.occupied H) D) →
    (∀ i : ℕ, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial) →
    (∀ d : ℕ, d ∈ [1,2,4,8,16] →
      Scalar k (SunExact.G k) (bs.prod*z) s g J D 0 (S/d)) →
    SunExact.BlockAt k

theorem finish_blocks : FinishBlocks := by
  intro k ell L s g J z S bs D hk lo hi ls sp gp jp slots pairs rad pos div lim start rank nest plan n hn
  obtain ⟨r,q,H,mx,hr,q1,q2,round,unique,bound,size,already,guarded,cost⟩ :=
    ranked_selection hk hn ell lo hi S pos div lim
  let F := occupied H
  have count : F.card ≤ k.primeCounting' := by
    unfold F
    rw [← occupied_rows]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact size)
  obtain ⟨p⟩ := place ls gp jp (by omega : bs.length+1+F.card+2*s ≤ k/2)
    (by omega) rad (rank hr H mx) nest
  obtain ⟨d,hd,sd,ds⟩ := SunInitial.cap q1 q2 div
  have cm : Common k r (SunExact.G k) F := free_modulus hr mx
  obtain ⟨w⟩ := p.certify (rows H) unique bound (occupied_rows H) sp jp cm (plan d hd)
  let ss := layout (SunExact.G k) z w.j w.ds w.ms
  obtain ⟨ext,perm,allow,guard,extSize,extMoment⟩ :=
    SunFill.extend (k:=k) (r:=r) (fixed:=rows H) (ss:=ss) w.fresh w.bound already guarded
  let b := mass ext + mass (base ss)
  let c := moment ext + moment (base ss)
  have extra : mass (base ss) ≤ ss.length + 3*(bs.prod*z) := layout_cost w.ready w.period w.ms
  change mass (rows H) ≤ charge k ell + k.primeCounting'*Nat.sqrt ((k-1).factorial) at cost
  have budget := split_cost q1 q2 start
  have sb : 32*b ≤ S/q := by unfold b; omega
  have st : 96*(bs.prod*z) ≤ S/q := by omega
  have initial := SunInitial.short hk sb st (show c ≤ k*b from extMoment) round.1 round.2 sd ds
  have sum : b + (S/q-b) = S/q := Nat.add_sub_of_le (by omega)
  refine SunBlock.build ext hk hr w.ready w.period w.valid initial perm allow w.flex guard ?_ ?_ _
  · exact sum.le.trans ((Nat.div_le_self _ _).trans lim)
  · change (n:ℤ) = ↑((b+(S/q-b))*r) + ↑(moment ext) + ↑(moment (base ss)) +
      ↑(bs.prod*z/2 : ℕ) + ((n:ℤ) - ↑(S/q*r) - ↑c - ↑(bs.prod*z/2 : ℕ))
    rw [sum]
    unfold c
    rw [Nat.cast_add]
    ring

theorem check_blocks {k : ℕ} {p : Sheet} (h : check k p = true) : SunExact.BlockAt k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,modulus_eq] at h
  obtain ⟨⟨⟨a,rad⟩,rank⟩,paths⟩ := h
  obtain ⟨hk,lo,hi,ext,ps,g,J,wide,slots,pairs,positive,div,lim,w,sq,cost⟩ := a
  have count := census_ok k
  have start := charge_le (l := p.l) w sq
  rw [multiple_eq] at div
  refine finish_blocks hk lo hi ext ps g J ?_ ?_ (radix_ok rad) positive div lim ?_ ?_ ?_
    (routes_ok hi.le paths)
  · exact (Nat.add_le_add_right (Nat.add_le_add_left count _) _).trans slots
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left count _) _) _).trans pairs
  · rw [Nat.add_assoc (k+3*(p.bs.prod*p.z))] at cost ⊢
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left start _)).trans cost
  · intro r hr H mx
    exact SunRank.enough hr mx (by omega) ((Nat.add_le_add_left count _).trans wide)
      (cap_tests _ (by omega) rank)
  · intro i si _
    exact (cap_after (nested k) si).le

theorem batch_blocks {k : ℕ} {ps : List Sheet} (h : batch k ps = true) :
    ∀ n : ℕ, k ≤ n → n < k+ps.length → SunExact.BlockAt n := by
  induction ps generalizing k with
  | nil => simp; intro n a b; omega
  | cons p ps ih =>
    simp only [batch,Bool.and_eq_true] at h
    intro n l u
    rw [List.length_cons] at u
    rcases l.eq_or_lt with rfl|low
    · exact check_blocks h.1
    · exact ih h.2 n low (by omega)

end SunTail
#print axioms SunTail.finish_blocks
#print axioms SunTail.batch_blocks
