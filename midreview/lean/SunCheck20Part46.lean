import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2040 : batch thin20 2040 4 = true := by decide +kernel
private theorem line20_2044 : batch thin20 2044 4 = true := by decide +kernel
private theorem line20_2048 : batch thin20 2048 4 = true := by decide +kernel
private theorem line20_2052 : batch thin20 2052 4 = true := by decide +kernel
private theorem line20_2056 : batch thin20 2056 4 = true := by decide +kernel
private theorem line20_2060 : batch thin20 2060 4 = true := by decide +kernel
private theorem line20_2064 : batch thin20 2064 4 = true := by decide +kernel
private theorem line20_2068 : batch thin20 2068 4 = true := by decide +kernel
private theorem line20_2072 : batch thin20 2072 4 = true := by decide +kernel
private theorem line20_2076 : batch thin20 2076 4 = true := by decide +kernel

theorem check20_46 : RangeOK thin20 2040 2080 :=
  (stitch (stitch (stitch (ofBatch line20_2040) (ofBatch line20_2044)) (stitch (ofBatch line20_2048) (stitch (ofBatch line20_2052) (ofBatch line20_2056)))) (stitch (stitch (ofBatch line20_2060) (ofBatch line20_2064)) (stitch (ofBatch line20_2068) (stitch (ofBatch line20_2072) (ofBatch line20_2076)))))

#print axioms SunPack.check20_46
end SunPack
