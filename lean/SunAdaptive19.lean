import SunCase19P00
import SunCase19P01
import SunCase19P02
import SunCase19P03
import SunCase19P04
import SunCase19P05
import SunCase19P06
import SunCase19P07
import SunCase19P08
import SunCase19P09
import SunCase19P10
import SunCase19P11
import SunCase19P12
import SunCase19P13
import SunCase19P14
import SunCase19P15
import SunCase19P16
import SunCase19P17
import SunCase19P18

/-! # All adaptive anchor positions at length 19 -/
namespace SunAdjust19
theorem adaptive19 (schedules : Jobs 19 family19) : SunExact.BlockAt 19 :=
  adjusted safe19 schedules (combine checked19_0 (combine checked19_1 (combine checked19_2 (combine checked19_3 (combine checked19_4 (combine checked19_5 (combine checked19_6 (combine checked19_7 (combine checked19_8 (combine checked19_9 (combine checked19_10 (combine checked19_11 (combine checked19_12 (combine checked19_13 (combine checked19_14 (combine checked19_15 (combine checked19_16 (combine checked19_17 checked19_18))))))))))))))))))
end SunAdjust19
#print axioms SunAdjust19.adaptive19
