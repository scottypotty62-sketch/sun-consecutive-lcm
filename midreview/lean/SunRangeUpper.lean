import SunRoute33
import SunRoute34
import SunRoute35
import SunRoute36
import SunRoute37
import SunRoute38
import SunRoute39
import SunRoute40
import SunRoute41
import SunRoute42
import SunRoute43
import SunRoute44
import SunRoute45
import SunRoute46
import SunRoute47
import SunRoute48
import SunRoute49

/-! The intermediate upper range, with all numerical inputs discharged. -/

namespace SunCases
set_option maxHeartbeats 3000000

theorem upper {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) : SunExact.BlockAt k := by
  interval_cases k
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47
  · exact at48
  · exact at49

#print axioms upper
end SunCases
