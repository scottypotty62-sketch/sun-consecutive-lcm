import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1072 : batch plan23 1072 4 = true := by decide +kernel
private theorem line23_1076 : batch plan23 1076 4 = true := by decide +kernel
private theorem line23_1080 : batch plan23 1080 4 = true := by decide +kernel
private theorem line23_1084 : batch plan23 1084 4 = true := by decide +kernel
private theorem line23_1088 : batch plan23 1088 4 = true := by decide +kernel
private theorem line23_1092 : batch plan23 1092 4 = true := by decide +kernel
private theorem line23_1096 : batch plan23 1096 4 = true := by decide +kernel
private theorem line23_1100 : batch plan23 1100 4 = true := by decide +kernel
private theorem line23_1104 : batch plan23 1104 4 = true := by decide +kernel
private theorem line23_1108 : batch plan23 1108 4 = true := by decide +kernel
private theorem line23_1112 : batch plan23 1112 4 = true := by decide +kernel
private theorem line23_1116 : batch plan23 1116 4 = true := by decide +kernel

theorem check23_18 : RangeOK plan23 1072 1120 :=
  (stitch (stitch (stitch (ofBatch line23_1072) (stitch (ofBatch line23_1076) (ofBatch line23_1080))) (stitch (ofBatch line23_1084) (stitch (ofBatch line23_1088) (ofBatch line23_1092)))) (stitch (stitch (ofBatch line23_1096) (stitch (ofBatch line23_1100) (ofBatch line23_1104))) (stitch (ofBatch line23_1108) (stitch (ofBatch line23_1112) (ofBatch line23_1116)))))

#print axioms SunPack.check23_18
end SunPack
