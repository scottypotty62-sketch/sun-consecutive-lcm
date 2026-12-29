import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2092 : batch plan19 2092 3 = true := by decide +kernel
private theorem line19_2095 : batch plan19 2095 3 = true := by decide +kernel
private theorem line19_2098 : batch plan19 2098 3 = true := by decide +kernel
private theorem line19_2101 : batch plan19 2101 3 = true := by decide +kernel
private theorem line19_2104 : batch plan19 2104 3 = true := by decide +kernel
private theorem line19_2107 : batch plan19 2107 3 = true := by decide +kernel
private theorem line19_2110 : batch plan19 2110 3 = true := by decide +kernel
private theorem line19_2113 : batch plan19 2113 3 = true := by decide +kernel
private theorem line19_2116 : batch plan19 2116 3 = true := by decide +kernel
private theorem line19_2119 : batch plan19 2119 3 = true := by decide +kernel
private theorem line19_2122 : batch plan19 2122 3 = true := by decide +kernel
private theorem line19_2125 : batch plan19 2125 3 = true := by decide +kernel

theorem check19_52 : RangeOK plan19 2092 2128 :=
  (stitch (stitch (stitch (ofBatch line19_2092) (stitch (ofBatch line19_2095) (ofBatch line19_2098))) (stitch (ofBatch line19_2101) (stitch (ofBatch line19_2104) (ofBatch line19_2107)))) (stitch (stitch (ofBatch line19_2110) (stitch (ofBatch line19_2113) (ofBatch line19_2116))) (stitch (ofBatch line19_2119) (stitch (ofBatch line19_2122) (ofBatch line19_2125)))))

#print axioms SunPack.check19_52
end SunPack
