import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2056 : batch plan19 2056 3 = true := by decide +kernel
private theorem line19_2059 : batch plan19 2059 3 = true := by decide +kernel
private theorem line19_2062 : batch plan19 2062 3 = true := by decide +kernel
private theorem line19_2065 : batch plan19 2065 3 = true := by decide +kernel
private theorem line19_2068 : batch plan19 2068 3 = true := by decide +kernel
private theorem line19_2071 : batch plan19 2071 3 = true := by decide +kernel
private theorem line19_2074 : batch plan19 2074 3 = true := by decide +kernel
private theorem line19_2077 : batch plan19 2077 3 = true := by decide +kernel
private theorem line19_2080 : batch plan19 2080 3 = true := by decide +kernel
private theorem line19_2083 : batch plan19 2083 3 = true := by decide +kernel
private theorem line19_2086 : batch plan19 2086 3 = true := by decide +kernel
private theorem line19_2089 : batch plan19 2089 3 = true := by decide +kernel

theorem check19_51 : RangeOK plan19 2056 2092 :=
  (stitch (stitch (stitch (ofBatch line19_2056) (stitch (ofBatch line19_2059) (ofBatch line19_2062))) (stitch (ofBatch line19_2065) (stitch (ofBatch line19_2068) (ofBatch line19_2071)))) (stitch (stitch (ofBatch line19_2074) (stitch (ofBatch line19_2077) (ofBatch line19_2080))) (stitch (ofBatch line19_2083) (stitch (ofBatch line19_2086) (ofBatch line19_2089)))))

#print axioms SunPack.check19_51
end SunPack
