import MidCosts
import MidRank
import MidPath
import MidLadders
import TailBridge

/-!
# Reduction of intermediate lengths to endpoint checks

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The factorial, owner, exponent and geometry inequalities in an entire
band follow from the tests at its two endpoints. The prime bound and
ratio test are separated for sharing their arithmetic certificates.
-/

namespace SunMid

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def tests (a c l P : ℕ) (b : Band) : Bool :=
  decide (301 ≤ a ∧ 2^l ≤ a ∧ c < 2^(l+1) ∧ c < 4096 ∧
    100*b.L ≤ 39*a ∧ 0 < b.s ∧ 0 < b.g ∧ 0 < b.J ∧
    13+P+2*b.s ≤ a/2 ∧ 2*b.J+b.g-1+P+2*b.s+26 ≤ a ∧ 4*c ≤ b.g*2048) &&
  decide (18 ≤ b.e ∧ b.e ≤ b.w ∧ 78 ≤ b.w ∧ 78 ≤ b.R ∧
    c-1+b.w ≤ b.B ∧ b.N ≤ b.B+(b.w+4+(b.e-1)*b.hi) ∧ b.w+4 ≤ 65+16*b.lo ∧
    b.N ≤ (b.R-78)*(b.L-P-b.s+1) ∧ P+b.s ≤ b.L) &&
  decide (testIndex a l b.R ∧ M a % (2^(b.R+12)) = 0 ∧
    2^(2*(b.R+25)) ≤ M a ∧ M c < 2^b.N)

theorem band {k a c l P m : ℕ} {b : Band} {ds : List ℕ}
    (ak : a ≤ k) (kc : k ≤ c)
    (data : tests a c l P b = true)
    (precision : rungs m b.e b.w ds = true) (m0 : m ≤ a)
    (count : c.primeCounting' ≤ P)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨⟨⟨start,p1,p2,last,left,spos,gpos,jpos,pairs,rest,transition_ok⟩,
    large,mid,exp,save,fit,fast,slow,cut,wide⟩,idx,parity,ml,mu⟩ := data
  have hk := start.trans ak
  have up := kc.trans_lt last
  have pk := (Nat.monotone_primeCounting' kc).trans count
  have floorM : 2^(2*(b.R+25)) ≤ M k :=
    ml.trans (Nat.factorial_le (Nat.sub_le_sub_right ak 1))
  have budget : M k < 2^b.N :=
    (Nat.factorial_le (Nat.sub_le_sub_right kc 1)).trans_lt mu
  have bounds : Bounds k b :=
    ⟨up,gpos,spos,(Nat.mul_le_mul_left _ kc).trans transition_ok,large,mid,exp,
     save,budget,(Nat.add_le_add_right (Nat.sub_le_sub_right kc 1) _).trans fit,fast,slow⟩
  have owner := owner_cost start ak idx (Nat.dvd_of_mod_eq_zero parity)
  obtain ⟨S,pos,div,lim,room,cost⟩ := slope up save floorM (by omega) owner
  have high := high_net hk (m0.trans ak) up precision
  have nd : digits.length=12 := by decide
  have f : SunTail.Finish := @SunTail.finish
  unfold SunTail.Finish at f
  refine @f k l b.L b.s b.g b.J 64 S digits (need k b) (by omega)
    (p1.trans ak) (kc.trans_lt p2) (left.trans (Nat.mul_le_mul_left _ ak))
    spos gpos jpos (by omega) (by omega) (places hk) pos div lim ?_ ?_ ?_ ?_
  · rw [total]
    exact cost
  · intro r hr H _
    exact enough hr H (by omega) budget cut wide pk
  · exact fun _ hi _ => mid_capacity hk hi
  · intro d _
    rw [total]
    exact full_path bounds low high ((Nat.mul_le_mul_right _ (Nat.div_le_self S d)).trans room)

#print axioms SunMid.band
end SunMid
