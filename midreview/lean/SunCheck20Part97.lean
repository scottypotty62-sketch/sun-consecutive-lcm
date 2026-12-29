import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_4080 : batch thin20 4080 4 = true := by decide +kernel
private theorem line20_4084 : batch thin20 4084 4 = true := by decide +kernel
private theorem line20_4088 : batch thin20 4088 4 = true := by decide +kernel
private theorem line20_4092 : batch thin20 4092 4 = true := by decide +kernel
private theorem line20_4096 : batch thin20 4096 4 = true := by decide +kernel
private theorem line20_4100 : batch thin20 4100 4 = true := by decide +kernel
private theorem line20_4104 : batch thin20 4104 4 = true := by decide +kernel
private theorem line20_4108 : batch thin20 4108 4 = true := by decide +kernel
private theorem line20_4112 : batch thin20 4112 4 = true := by decide +kernel
private theorem line20_4116 : batch thin20 4116 4 = true := by decide +kernel

theorem check20_97 : RangeOK thin20 4080 4120 :=
  (stitch (stitch (stitch (ofBatch line20_4080) (ofBatch line20_4084)) (stitch (ofBatch line20_4088) (stitch (ofBatch line20_4092) (ofBatch line20_4096)))) (stitch (stitch (ofBatch line20_4100) (ofBatch line20_4104)) (stitch (ofBatch line20_4108) (stitch (ofBatch line20_4112) (ofBatch line20_4116)))))

#print axioms SunPack.check20_97
end SunPack
