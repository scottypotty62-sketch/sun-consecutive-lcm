import SunKeepMid
import SunFinite
import SunLong

/-!
# Large-length H4 certificates before converting to sums
-/
namespace SunKeep

theorem blocks_small {k : ℕ} (h50 : 50 ≤ k) (limit : k ≤ 300) : SunExact.BlockAt k := by
  rcases lt_or_ge k 70 with u|h70
  · exact SunTail.blocks50_69 k h50 u
  rcases lt_or_ge k 90 with u|h90
  · exact SunTail.blocks70_89 k h70 u
  rcases lt_or_ge k 110 with u|h110
  · exact SunTail.blocks90_109 k h90 u
  rcases lt_or_ge k 130 with u|h130
  · exact SunTail.blocks110_129 k h110 u
  rcases lt_or_ge k 150 with u|h150
  · exact SunTail.blocks130_149 k h130 u
  rcases lt_or_ge k 170 with u|h170
  · exact SunTail.blocks150_169 k h150 u
  rcases lt_or_ge k 190 with u|h190
  · exact SunTail.blocks170_189 k h170 u
  rcases lt_or_ge k 210 with u|h210
  · exact SunTail.blocks190_209 k h190 u
  rcases lt_or_ge k 230 with u|h230
  · exact SunTail.blocks210_229 k h210 u
  rcases lt_or_ge k 250 with u|h250
  · exact SunTail.blocks230_249 k h230 u
  rcases lt_or_ge k 270 with u|h270
  · exact SunTail.blocks250_269 k h250 u
  rcases lt_or_ge k 290 with u|h290
  · exact SunTail.blocks270_289 k h270 u
  exact SunTail.blocks290_300 k h290 (Nat.lt_succ_of_le limit)


theorem blocks {k : ℕ} (hk : 50 ≤ k) : SunExact.BlockAt k := by
  rcases le_or_gt k 300 with l|l
  · exact blocks_small hk l
  rcases lt_or_ge k 4096 with m|m
  · exact SunMid.blocks_mid l m
  · exact SunLong.blocks m

theorem h4 (h : ∀ k, 23 ≤ k → k ≤ 49 → SunExact.BlockAt k) :
    OMA.R_mo_507228_c2_R2.H4 := by
  apply SunExact.by_blocks
  intro k hk
  rcases le_or_gt k 49 with m|m
  · exact h k hk m
  · exact blocks m

end SunKeep
#print axioms SunKeep.blocks
#print axioms SunKeep.h4
