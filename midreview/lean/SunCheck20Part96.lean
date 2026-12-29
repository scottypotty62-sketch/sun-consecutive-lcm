import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_4040 : batch thin20 4040 4 = true := by decide +kernel
private theorem line20_4044 : batch thin20 4044 4 = true := by decide +kernel
private theorem line20_4048 : batch thin20 4048 4 = true := by decide +kernel
private theorem line20_4052 : batch thin20 4052 4 = true := by decide +kernel
private theorem line20_4056 : batch thin20 4056 4 = true := by decide +kernel
private theorem line20_4060 : batch thin20 4060 4 = true := by decide +kernel
private theorem line20_4064 : batch thin20 4064 4 = true := by decide +kernel
private theorem line20_4068 : batch thin20 4068 4 = true := by decide +kernel
private theorem line20_4072 : batch thin20 4072 4 = true := by decide +kernel
private theorem line20_4076 : batch thin20 4076 4 = true := by decide +kernel

theorem check20_96 : RangeOK thin20 4040 4080 :=
  (stitch (stitch (stitch (ofBatch line20_4040) (ofBatch line20_4044)) (stitch (ofBatch line20_4048) (stitch (ofBatch line20_4052) (ofBatch line20_4056)))) (stitch (stitch (ofBatch line20_4060) (ofBatch line20_4064)) (stitch (ofBatch line20_4068) (stitch (ofBatch line20_4072) (ofBatch line20_4076)))))

#print axioms SunPack.check20_96
end SunPack
