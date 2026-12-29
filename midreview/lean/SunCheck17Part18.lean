import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1072 : batch plan17 1072 4 = true := by decide +kernel
private theorem line17_1076 : batch plan17 1076 4 = true := by decide +kernel
private theorem line17_1080 : batch plan17 1080 4 = true := by decide +kernel
private theorem line17_1084 : batch plan17 1084 4 = true := by decide +kernel
private theorem line17_1088 : batch plan17 1088 4 = true := by decide +kernel
private theorem line17_1092 : batch plan17 1092 4 = true := by decide +kernel
private theorem line17_1096 : batch plan17 1096 4 = true := by decide +kernel
private theorem line17_1100 : batch plan17 1100 4 = true := by decide +kernel
private theorem line17_1104 : batch plan17 1104 4 = true := by decide +kernel
private theorem line17_1108 : batch plan17 1108 4 = true := by decide +kernel
private theorem line17_1112 : batch plan17 1112 4 = true := by decide +kernel
private theorem line17_1116 : batch plan17 1116 4 = true := by decide +kernel

theorem check17_18 : RangeOK plan17 1072 1120 :=
  (stitch (stitch (stitch (ofBatch line17_1072) (stitch (ofBatch line17_1076) (ofBatch line17_1080))) (stitch (ofBatch line17_1084) (stitch (ofBatch line17_1088) (ofBatch line17_1092)))) (stitch (stitch (ofBatch line17_1096) (stitch (ofBatch line17_1100) (ofBatch line17_1104))) (stitch (ofBatch line17_1108) (stitch (ofBatch line17_1112) (ofBatch line17_1116)))))

#print axioms SunPack.check17_18
end SunPack
