import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1136 : batch plan32 1136 4 = true := by decide +kernel
private theorem line32_1140 : batch plan32 1140 4 = true := by decide +kernel
private theorem line32_1144 : batch plan32 1144 4 = true := by decide +kernel
private theorem line32_1148 : batch plan32 1148 4 = true := by decide +kernel
private theorem line32_1152 : batch plan32 1152 4 = true := by decide +kernel
private theorem line32_1156 : batch plan32 1156 4 = true := by decide +kernel
private theorem line32_1160 : batch plan32 1160 4 = true := by decide +kernel
private theorem line32_1164 : batch plan32 1164 4 = true := by decide +kernel
private theorem line32_1168 : batch plan32 1168 4 = true := by decide +kernel
private theorem line32_1172 : batch plan32 1172 4 = true := by decide +kernel
private theorem line32_1176 : batch plan32 1176 4 = true := by decide +kernel
private theorem line32_1180 : batch plan32 1180 4 = true := by decide +kernel

theorem check32_14 : RangeOK plan32 1136 1184 :=
  (stitch (stitch (stitch (ofBatch line32_1136) (stitch (ofBatch line32_1140) (ofBatch line32_1144))) (stitch (ofBatch line32_1148) (stitch (ofBatch line32_1152) (ofBatch line32_1156)))) (stitch (stitch (ofBatch line32_1160) (stitch (ofBatch line32_1164) (ofBatch line32_1168))) (stitch (ofBatch line32_1172) (stitch (ofBatch line32_1176) (ofBatch line32_1180)))))

#print axioms SunPack.check32_14
end SunPack
