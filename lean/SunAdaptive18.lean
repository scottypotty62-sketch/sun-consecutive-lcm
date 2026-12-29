import SunCase18P00
import SunCase18P01
import SunCase18P02
import SunCase18P03
import SunCase18P04
import SunCase18P05
import SunCase18P06
import SunCase18P07
import SunCase18P08
import SunCase18P09
import SunCase18P10
import SunCase18P11
import SunCase18P12
import SunCase18P13
import SunCase18P14
import SunCase18P15
import SunCase18P16
import SunCase18P17

/-! # All adaptive anchor positions at length 18 -/
namespace SunAdjust18
theorem adaptive18 (schedules : Jobs 18 family18) : SunRelax.FlexibleAt :=
  adjusted safe18 schedules (combine checked18_0 (combine checked18_1 (combine checked18_2 (combine checked18_3 (combine checked18_4 (combine checked18_5 (combine checked18_6 (combine checked18_7 (combine checked18_8 (combine checked18_9 (combine checked18_10 (combine checked18_11 (combine checked18_12 (combine checked18_13 (combine checked18_14 (combine checked18_15 (combine checked18_16 checked18_17)))))))))))))))))
end SunAdjust18
#print axioms SunAdjust18.adaptive18
