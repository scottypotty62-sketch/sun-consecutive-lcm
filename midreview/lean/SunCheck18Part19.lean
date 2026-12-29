import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1120 : batch plan18 1120 4 = true := by decide +kernel
private theorem line18_1124 : batch plan18 1124 4 = true := by decide +kernel
private theorem line18_1128 : batch plan18 1128 4 = true := by decide +kernel
private theorem line18_1132 : batch plan18 1132 4 = true := by decide +kernel
private theorem line18_1136 : batch plan18 1136 4 = true := by decide +kernel
private theorem line18_1140 : batch plan18 1140 4 = true := by decide +kernel
private theorem line18_1144 : batch plan18 1144 4 = true := by decide +kernel
private theorem line18_1148 : batch plan18 1148 4 = true := by decide +kernel
private theorem line18_1152 : batch plan18 1152 4 = true := by decide +kernel
private theorem line18_1156 : batch plan18 1156 4 = true := by decide +kernel
private theorem line18_1160 : batch plan18 1160 4 = true := by decide +kernel
private theorem line18_1164 : batch plan18 1164 4 = true := by decide +kernel

theorem check18_19 : RangeOK plan18 1120 1168 :=
  (stitch (stitch (stitch (ofBatch line18_1120) (stitch (ofBatch line18_1124) (ofBatch line18_1128))) (stitch (ofBatch line18_1132) (stitch (ofBatch line18_1136) (ofBatch line18_1140)))) (stitch (stitch (ofBatch line18_1144) (stitch (ofBatch line18_1148) (ofBatch line18_1152))) (stitch (ofBatch line18_1156) (stitch (ofBatch line18_1160) (ofBatch line18_1164)))))

#print axioms SunPack.check18_19
end SunPack
