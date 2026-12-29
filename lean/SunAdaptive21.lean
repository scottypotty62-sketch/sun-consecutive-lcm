import SunCase21P00
import SunCase21P01
import SunCase21P02
import SunCase21P03
import SunCase21P04
import SunCase21P05
import SunCase21P06
import SunCase21P07
import SunCase21P08
import SunCase21P09
import SunCase21P10
import SunCase21P11
import SunCase21P12
import SunCase21P13
import SunCase21P14
import SunCase21P15
import SunCase21P16
import SunCase21P17
import SunCase21P18
import SunCase21P19
import SunCase21P20

/-! # All adaptive anchor positions at length 21 -/
namespace SunAdjust21
theorem adaptive21 (schedules : Jobs 21 family21) : SunExact.BlockAt 21 :=
  adjusted safe21 schedules (combine checked21_0 (combine checked21_1 (combine checked21_2 (combine checked21_3 (combine checked21_4 (combine checked21_5 (combine checked21_6 (combine checked21_7 (combine checked21_8 (combine checked21_9 (combine checked21_10 (combine checked21_11 (combine checked21_12 (combine checked21_13 (combine checked21_14 (combine checked21_15 (combine checked21_16 (combine checked21_17 (combine checked21_18 (combine checked21_19 checked21_20))))))))))))))))))))
end SunAdjust21
#print axioms SunAdjust21.adaptive21
