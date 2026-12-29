import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1088 : batch plan32 1088 4 = true := by decide +kernel
private theorem line32_1092 : batch plan32 1092 4 = true := by decide +kernel
private theorem line32_1096 : batch plan32 1096 4 = true := by decide +kernel
private theorem line32_1100 : batch plan32 1100 4 = true := by decide +kernel
private theorem line32_1104 : batch plan32 1104 4 = true := by decide +kernel
private theorem line32_1108 : batch plan32 1108 4 = true := by decide +kernel
private theorem line32_1112 : batch plan32 1112 4 = true := by decide +kernel
private theorem line32_1116 : batch plan32 1116 4 = true := by decide +kernel
private theorem line32_1120 : batch plan32 1120 4 = true := by decide +kernel
private theorem line32_1124 : batch plan32 1124 4 = true := by decide +kernel
private theorem line32_1128 : batch plan32 1128 4 = true := by decide +kernel
private theorem line32_1132 : batch plan32 1132 4 = true := by decide +kernel

theorem check32_13 : RangeOK plan32 1088 1136 :=
  (stitch (stitch (stitch (ofBatch line32_1088) (stitch (ofBatch line32_1092) (ofBatch line32_1096))) (stitch (ofBatch line32_1100) (stitch (ofBatch line32_1104) (ofBatch line32_1108)))) (stitch (stitch (ofBatch line32_1112) (stitch (ofBatch line32_1116) (ofBatch line32_1120))) (stitch (ofBatch line32_1124) (stitch (ofBatch line32_1128) (ofBatch line32_1132)))))

#print axioms SunPack.check32_13
end SunPack
