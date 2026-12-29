import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1120 : batch plan23 1120 4 = true := by decide +kernel
private theorem line23_1124 : batch plan23 1124 4 = true := by decide +kernel
private theorem line23_1128 : batch plan23 1128 4 = true := by decide +kernel
private theorem line23_1132 : batch plan23 1132 4 = true := by decide +kernel
private theorem line23_1136 : batch plan23 1136 4 = true := by decide +kernel
private theorem line23_1140 : batch plan23 1140 4 = true := by decide +kernel
private theorem line23_1144 : batch plan23 1144 4 = true := by decide +kernel
private theorem line23_1148 : batch plan23 1148 4 = true := by decide +kernel
private theorem line23_1152 : batch plan23 1152 4 = true := by decide +kernel
private theorem line23_1156 : batch plan23 1156 4 = true := by decide +kernel
private theorem line23_1160 : batch plan23 1160 4 = true := by decide +kernel
private theorem line23_1164 : batch plan23 1164 4 = true := by decide +kernel

theorem check23_19 : RangeOK plan23 1120 1168 :=
  (stitch (stitch (stitch (ofBatch line23_1120) (stitch (ofBatch line23_1124) (ofBatch line23_1128))) (stitch (ofBatch line23_1132) (stitch (ofBatch line23_1136) (ofBatch line23_1140)))) (stitch (stitch (ofBatch line23_1144) (stitch (ofBatch line23_1148) (ofBatch line23_1152))) (stitch (ofBatch line23_1156) (stitch (ofBatch line23_1160) (ofBatch line23_1164)))))

#print axioms SunPack.check23_19
end SunPack
