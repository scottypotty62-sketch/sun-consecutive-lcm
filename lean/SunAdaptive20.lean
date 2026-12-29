import SunCase20P00
import SunCase20P01
import SunCase20P02
import SunCase20P03
import SunCase20P04
import SunCase20P05
import SunCase20P06
import SunCase20P07
import SunCase20P08
import SunCase20P09
import SunCase20P10
import SunCase20P11
import SunCase20P12
import SunCase20P13
import SunCase20P14
import SunCase20P15
import SunCase20P16
import SunCase20P17
import SunCase20P18
import SunCase20P19

/-! # All adaptive anchor positions at length 20 -/
namespace SunAdjust20
theorem adaptive20 (schedules : Jobs 20 family20) : SunExact.BlockAt 20 :=
  adjusted safe20 schedules (combine checked20_0 (combine checked20_1 (combine checked20_2 (combine checked20_3 (combine checked20_4 (combine checked20_5 (combine checked20_6 (combine checked20_7 (combine checked20_8 (combine checked20_9 (combine checked20_10 (combine checked20_11 (combine checked20_12 (combine checked20_13 (combine checked20_14 (combine checked20_15 (combine checked20_16 (combine checked20_17 (combine checked20_18 checked20_19)))))))))))))))))))
end SunAdjust20
#print axioms SunAdjust20.adaptive20
