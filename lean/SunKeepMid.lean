import SunMid
import SunKeep
/-!
# Weighted blocks for every intermediate band

This version reuses all numerical lemmas of the exact sum theorem.
It exports the block before converting to an ordinary sum.
-/
namespace SunMid
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem band_blocks {k a c l P m : ℕ} {b : Band} {ds : List ℕ}
    (ak : a ≤ k) (kc : k ≤ c)
    (data : tests a c l P b = true)
    (precision : rungs m b.e b.w ds = true) (m0 : m ≤ a)
    (count : c.primeCounting' ≤ P)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k := by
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
  have f : SunTail.FinishBlocks := @SunTail.finish_blocks
  unfold SunTail.FinishBlocks at f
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

theorem witness301 {k : ℕ} (ak : 301 ≤ k) (kc : k ≤ 337)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests301 check26 (by decide) count337 low

theorem witness338 {k : ℕ} (ak : 338 ≤ k) (kc : k ≤ 381)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests338 check26 (by decide) count381 low

theorem witness382 {k : ℕ} (ak : 382 ≤ k) (kc : k ≤ 439)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests382 check28 (by decide) count439 low

theorem witness440 {k : ℕ} (ak : 440 ≤ k) (kc : k ≤ 511)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests440 check32 (by decide) count511 low

theorem witness512 {k : ℕ} (ak : 512 ≤ k) (kc : k ≤ 618)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests512 check32 (by decide) count618 low

theorem witness619 {k : ℕ} (ak : 619 ≤ k) (kc : k ≤ 773)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests619 check38 (by decide) count773 low

theorem witness774 {k : ℕ} (ak : 774 ≤ k) (kc : k ≤ 1013)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests774 check42 (by decide) count1013 low

theorem witness1014 {k : ℕ} (ak : 1014 ≤ k) (kc : k ≤ 1023)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests1014 check42 (by decide) count1023 low

theorem witness1024 {k : ℕ} (ak : 1024 ≤ k) (kc : k ≤ 1399)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests1024 check46 (by decide) count1399 low

theorem witness1400 {k : ℕ} (ak : 1400 ≤ k) (kc : k ≤ 2003)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests1400 check46 (by decide) count2003 low

theorem witness2004 {k : ℕ} (ak : 2004 ≤ k) (kc : k ≤ 2047)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests2004 check46 (by decide) count2047 low

theorem witness2048 {k : ℕ} (ak : 2048 ≤ k) (kc : k ≤ 3007)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests2048 check46 (by decide) count3007 low

theorem witness3008 {k : ℕ} (ak : 3008 ≤ k) (kc : k ≤ 4095)
    (low : Low k (SunExact.G k)) : SunExact.BlockAt k :=
  band_blocks ak kc tests3008 check46 (by decide) count4095 low

theorem blocks_mid {k : ℕ} (hk : 301 ≤ k) (up : k < 4096) : SunExact.BlockAt k := by
  have low := low_net hk up
  by_cases h337 : k ≤ 337
  · exact witness301 (by omega) h337 low
  by_cases h381 : k ≤ 381
  · exact witness338 (by omega) h381 low
  by_cases h439 : k ≤ 439
  · exact witness382 (by omega) h439 low
  by_cases h511 : k ≤ 511
  · exact witness440 (by omega) h511 low
  by_cases h618 : k ≤ 618
  · exact witness512 (by omega) h618 low
  by_cases h773 : k ≤ 773
  · exact witness619 (by omega) h773 low
  by_cases h1013 : k ≤ 1013
  · exact witness774 (by omega) h1013 low
  by_cases h1023 : k ≤ 1023
  · exact witness1014 (by omega) h1023 low
  by_cases h1399 : k ≤ 1399
  · exact witness1024 (by omega) h1399 low
  by_cases h2003 : k ≤ 2003
  · exact witness1400 (by omega) h2003 low
  by_cases h2047 : k ≤ 2047
  · exact witness2004 (by omega) h2047 low
  by_cases h3007 : k ≤ 3007
  · exact witness2048 (by omega) h3007 low
  exact witness3008 (by omega) (by omega) low

end SunMid
#print axioms SunMid.blocks_mid
