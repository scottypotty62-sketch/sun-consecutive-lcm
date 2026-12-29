import MidBand

/-!
# Thirteen interval certificates, from 301 through 4095

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The endpoints, counts and factorial comparisons are checked in Lean.
Each prime-count bound starts where the preceding bound ended.
-/

namespace SunMid
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem count337 : (337:ℕ).primeCounting' ≤ 67 :=
  SunTail.count_bound (le_refl _) (by decide +kernel)
theorem tests301 : tests 301 337 8 67 ⟨117,1,34,280,2341,26,378,50,20⟩ = true := by decide +kernel
theorem cover301 {k : ℕ} (ak : 301 ≤ k) (kc : k ≤ 337)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests301 check26 (by decide) count337 low

theorem count381 : (381:ℕ).primeCounting' ≤ 75 :=
  (SunTail.tally_ok (n:=44) count337).trans (by decide +kernel)
theorem tests338 : tests 338 381 8 75 ⟨131,1,35,318,2714,26,378,63,20⟩ = true := by decide +kernel
theorem cover338 {k : ℕ} (ak : 338 ≤ k) (kc : k ≤ 381)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests338 check26 (by decide) count381 low

theorem count439 : (439:ℕ).primeCounting' ≤ 84 :=
  (SunTail.tally_ok (n:=58) count381).trans (by decide +kernel)
theorem tests382 : tests 382 439 8 84 ⟨148,1,41,362,3218,28,447,70,25⟩ = true := by decide +kernel
theorem cover382 {k : ℕ} (ak : 382 ≤ k) (kc : k ≤ 439)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests382 check28 (by decide) count439 low

theorem count511 : (511:ℕ).primeCounting' ≤ 97 :=
  (SunTail.tally_ok (n:=72) count439).trans (by decide +kernel)
theorem tests440 : tests 440 511 8 97 ⟨171,1,52,420,3858,32,571,71,32⟩ = true := by decide +kernel
theorem cover440 {k : ℕ} (ak : 440 ≤ k) (kc : k ≤ 511)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests440 check32 (by decide) count511 low

theorem count618 : (618:ℕ).primeCounting' ≤ 113 :=
  (SunTail.tally_ok (n:=107) count511).trans (by decide +kernel)
theorem tests512 : tests 512 618 9 113 ⟨199,2,55,488,4835,32,571,99,32⟩ = true := by decide +kernel
theorem cover512 {k : ℕ} (ak : 512 ≤ k) (kc : k ≤ 618)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests512 check32 (by decide) count618 low

theorem count773 : (773:ℕ).primeCounting' ≤ 136 :=
  (SunTail.tally_ok (n:=155) count618).trans (by decide +kernel)
theorem tests619 : tests 619 773 9 136 ⟨241,2,75,595,6298,38,785,107,46⟩ = true := by decide +kernel
theorem cover619 {k : ℕ} (ak : 619 ≤ k) (kc : k ≤ 773)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests619 check38 (by decide) count773 low

theorem count1013 : (1013:ℕ).primeCounting' ≤ 169 :=
  (SunTail.tally_ok (n:=240) count773).trans (by decide +kernel)
theorem tests774 : tests 774 1013 9 169 ⟨301,2,93,751,8650,42,933,141,55⟩ = true := by decide +kernel
theorem cover774 {k : ℕ} (ak : 774 ≤ k) (kc : k ≤ 1013)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests774 check42 (by decide) count1013 low

theorem count1023 : (1023:ℕ).primeCounting' ≤ 172 :=
  (SunTail.tally_ok (n:=10) count1013).trans (by decide +kernel)
theorem tests1014 : tests 1014 1023 9 172 ⟨395,2,75,992,8750,42,933,143,55⟩ = true := by decide +kernel
theorem cover1014 {k : ℕ} (ak : 1014 ≤ k) (kc : k ≤ 1023)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests1014 check42 (by decide) count1023 low

theorem count1399 : (1399:ℕ).primeCounting' ≤ 221 :=
  (SunTail.tally_ok (n:=376) count1023).trans (by decide +kernel)
theorem tests1024 : tests 1024 1399 10 221 ⟨399,4,120,993,12598,46,1138,199,68⟩ = true := by decide +kernel
theorem cover1024 {k : ℕ} (ak : 1024 ≤ k) (kc : k ≤ 1399)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests1024 check46 (by decide) count1399 low

theorem count2003 : (2003:ℕ).primeCounting' ≤ 303 :=
  (SunTail.tally_ok (n:=604) count1399).trans (by decide +kernel)
theorem tests1400 : tests 1400 2003 10 303 ⟨546,4,137,1372,19075,46,1138,329,68⟩ = true := by decide +kernel
theorem cover1400 {k : ℕ} (ak : 1400 ≤ k) (kc : k ≤ 2003)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests1400 check46 (by decide) count2003 low

theorem count2047 : (2047:ℕ).primeCounting' ≤ 309 :=
  (SunTail.tally_ok (n:=44) count2003).trans (by decide +kernel)
theorem tests2004 : tests 2004 2047 10 309 ⟨781,4,94,1979,19559,46,1138,339,68⟩ = true := by decide +kernel
theorem cover2004 {k : ℕ} (ak : 2004 ≤ k) (kc : k ≤ 2047)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests2004 check46 (by decide) count2047 low

theorem count3007 : (3007:ℕ).primeCounting' ≤ 431 :=
  (SunTail.tally_ok (n:=960) count2047).trans (by decide +kernel)
theorem tests2048 : tests 2048 3007 11 431 ⟨798,8,166,2005,30401,46,1138,558,68⟩ = true := by decide +kernel
theorem cover2048 {k : ℕ} (ak : 2048 ≤ k) (kc : k ≤ 3007)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests2048 check46 (by decide) count3007 low

theorem count4095 : (4095:ℕ).primeCounting' ≤ 564 :=
  (SunTail.tally_ok (n:=1088) count3007).trans (by decide +kernel)
theorem tests3008 : tests 3008 4095 11 564 ⟨1173,8,175,2973,43227,46,1138,819,68⟩ = true := by decide +kernel
theorem cover3008 {k : ℕ} (ak : 3008 ≤ k) (kc : k ≤ 4095)
    (low : Low k (SunExact.G k)) : SunExact.ExactAt k :=
  band ak kc tests3008 check46 (by decide) count4095 low

#print axioms SunMid.cover301
#print axioms SunMid.cover3008
end SunMid
