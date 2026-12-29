import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1120 : batch plan17 1120 4 = true := by decide +kernel
private theorem line17_1124 : batch plan17 1124 4 = true := by decide +kernel
private theorem line17_1128 : batch plan17 1128 4 = true := by decide +kernel
private theorem line17_1132 : batch plan17 1132 4 = true := by decide +kernel
private theorem line17_1136 : batch plan17 1136 4 = true := by decide +kernel
private theorem line17_1140 : batch plan17 1140 4 = true := by decide +kernel
private theorem line17_1144 : batch plan17 1144 4 = true := by decide +kernel
private theorem line17_1148 : batch plan17 1148 4 = true := by decide +kernel
private theorem line17_1152 : batch plan17 1152 4 = true := by decide +kernel
private theorem line17_1156 : batch plan17 1156 4 = true := by decide +kernel
private theorem line17_1160 : batch plan17 1160 4 = true := by decide +kernel
private theorem line17_1164 : batch plan17 1164 4 = true := by decide +kernel

theorem check17_19 : RangeOK plan17 1120 1168 :=
  (stitch (stitch (stitch (ofBatch line17_1120) (stitch (ofBatch line17_1124) (ofBatch line17_1128))) (stitch (ofBatch line17_1132) (stitch (ofBatch line17_1136) (ofBatch line17_1140)))) (stitch (stitch (ofBatch line17_1144) (stitch (ofBatch line17_1148) (ofBatch line17_1152))) (stitch (ofBatch line17_1156) (stitch (ofBatch line17_1160) (ofBatch line17_1164)))))

#print axioms SunPack.check17_19
end SunPack
