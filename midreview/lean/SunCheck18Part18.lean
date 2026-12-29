import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1072 : batch plan18 1072 4 = true := by decide +kernel
private theorem line18_1076 : batch plan18 1076 4 = true := by decide +kernel
private theorem line18_1080 : batch plan18 1080 4 = true := by decide +kernel
private theorem line18_1084 : batch plan18 1084 4 = true := by decide +kernel
private theorem line18_1088 : batch plan18 1088 4 = true := by decide +kernel
private theorem line18_1092 : batch plan18 1092 4 = true := by decide +kernel
private theorem line18_1096 : batch plan18 1096 4 = true := by decide +kernel
private theorem line18_1100 : batch plan18 1100 4 = true := by decide +kernel
private theorem line18_1104 : batch plan18 1104 4 = true := by decide +kernel
private theorem line18_1108 : batch plan18 1108 4 = true := by decide +kernel
private theorem line18_1112 : batch plan18 1112 4 = true := by decide +kernel
private theorem line18_1116 : batch plan18 1116 4 = true := by decide +kernel

theorem check18_18 : RangeOK plan18 1072 1120 :=
  (stitch (stitch (stitch (ofBatch line18_1072) (stitch (ofBatch line18_1076) (ofBatch line18_1080))) (stitch (ofBatch line18_1084) (stitch (ofBatch line18_1088) (ofBatch line18_1092)))) (stitch (stitch (ofBatch line18_1096) (stitch (ofBatch line18_1100) (ofBatch line18_1104))) (stitch (ofBatch line18_1108) (stitch (ofBatch line18_1112) (ofBatch line18_1116)))))

#print axioms SunPack.check18_18
end SunPack
