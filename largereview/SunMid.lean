import MidRows
import MidLow

/-!
# The exact sum criterion for all lengths 301 to 4095

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
-/

namespace SunMid

set_option maxHeartbeats 650000

theorem exact_mid {k : ℕ} (hk : 301 ≤ k) (up : k < 4096) : SunExact.ExactAt k := by
  have low := low_net hk up
  by_cases h337 : k ≤ 337
  · exact cover301 (by omega) h337 low
  by_cases h381 : k ≤ 381
  · exact cover338 (by omega) h381 low
  by_cases h439 : k ≤ 439
  · exact cover382 (by omega) h439 low
  by_cases h511 : k ≤ 511
  · exact cover440 (by omega) h511 low
  by_cases h618 : k ≤ 618
  · exact cover512 (by omega) h618 low
  by_cases h773 : k ≤ 773
  · exact cover619 (by omega) h773 low
  by_cases h1013 : k ≤ 1013
  · exact cover774 (by omega) h1013 low
  by_cases h1023 : k ≤ 1023
  · exact cover1014 (by omega) h1023 low
  by_cases h1399 : k ≤ 1399
  · exact cover1024 (by omega) h1399 low
  by_cases h2003 : k ≤ 2003
  · exact cover1400 (by omega) h2003 low
  by_cases h2047 : k ≤ 2047
  · exact cover2004 (by omega) h2047 low
  by_cases h3007 : k ≤ 3007
  · exact cover2048 (by omega) h3007 low
  exact cover3008 (by omega) (by omega) low

#print axioms SunMid.exact_mid
end SunMid
