import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_992 : batch plan32 992 4 = true := by decide +kernel
private theorem line32_996 : batch plan32 996 4 = true := by decide +kernel
private theorem line32_1000 : batch plan32 1000 4 = true := by decide +kernel
private theorem line32_1004 : batch plan32 1004 4 = true := by decide +kernel
private theorem line32_1008 : batch plan32 1008 4 = true := by decide +kernel
private theorem line32_1012 : batch plan32 1012 4 = true := by decide +kernel
private theorem line32_1016 : batch plan32 1016 4 = true := by decide +kernel
private theorem line32_1020 : batch plan32 1020 4 = true := by decide +kernel
private theorem line32_1024 : batch plan32 1024 4 = true := by decide +kernel
private theorem line32_1028 : batch plan32 1028 4 = true := by decide +kernel
private theorem line32_1032 : batch plan32 1032 4 = true := by decide +kernel
private theorem line32_1036 : batch plan32 1036 4 = true := by decide +kernel

theorem check32_11 : RangeOK plan32 992 1040 :=
  (stitch (stitch (stitch (ofBatch line32_992) (stitch (ofBatch line32_996) (ofBatch line32_1000))) (stitch (ofBatch line32_1004) (stitch (ofBatch line32_1008) (ofBatch line32_1012)))) (stitch (stitch (ofBatch line32_1016) (stitch (ofBatch line32_1020) (ofBatch line32_1024))) (stitch (ofBatch line32_1028) (stitch (ofBatch line32_1032) (ofBatch line32_1036)))))

#print axioms SunPack.check32_11
end SunPack
