import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_4000 : batch thin20 4000 4 = true := by decide +kernel
private theorem line20_4004 : batch thin20 4004 4 = true := by decide +kernel
private theorem line20_4008 : batch thin20 4008 4 = true := by decide +kernel
private theorem line20_4012 : batch thin20 4012 4 = true := by decide +kernel
private theorem line20_4016 : batch thin20 4016 4 = true := by decide +kernel
private theorem line20_4020 : batch thin20 4020 4 = true := by decide +kernel
private theorem line20_4024 : batch thin20 4024 4 = true := by decide +kernel
private theorem line20_4028 : batch thin20 4028 4 = true := by decide +kernel
private theorem line20_4032 : batch thin20 4032 4 = true := by decide +kernel
private theorem line20_4036 : batch thin20 4036 4 = true := by decide +kernel

theorem check20_95 : RangeOK thin20 4000 4040 :=
  (stitch (stitch (stitch (ofBatch line20_4000) (ofBatch line20_4004)) (stitch (ofBatch line20_4008) (stitch (ofBatch line20_4012) (ofBatch line20_4016)))) (stitch (stitch (ofBatch line20_4020) (ofBatch line20_4024)) (stitch (ofBatch line20_4028) (stitch (ofBatch line20_4032) (ofBatch line20_4036)))))

#print axioms SunPack.check20_95
end SunPack
