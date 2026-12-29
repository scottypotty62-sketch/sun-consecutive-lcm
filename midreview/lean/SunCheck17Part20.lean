import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1168 : batch plan17 1168 4 = true := by decide +kernel
private theorem line17_1172 : batch plan17 1172 4 = true := by decide +kernel
private theorem line17_1176 : batch plan17 1176 4 = true := by decide +kernel
private theorem line17_1180 : batch plan17 1180 4 = true := by decide +kernel
private theorem line17_1184 : batch plan17 1184 4 = true := by decide +kernel
private theorem line17_1188 : batch plan17 1188 4 = true := by decide +kernel
private theorem line17_1192 : batch plan17 1192 4 = true := by decide +kernel
private theorem line17_1196 : batch plan17 1196 4 = true := by decide +kernel
private theorem line17_1200 : batch plan17 1200 4 = true := by decide +kernel
private theorem line17_1204 : batch plan17 1204 4 = true := by decide +kernel
private theorem line17_1208 : batch plan17 1208 4 = true := by decide +kernel
private theorem line17_1212 : batch plan17 1212 4 = true := by decide +kernel

theorem check17_20 : RangeOK plan17 1168 1216 :=
  (stitch (stitch (stitch (ofBatch line17_1168) (stitch (ofBatch line17_1172) (ofBatch line17_1176))) (stitch (ofBatch line17_1180) (stitch (ofBatch line17_1184) (ofBatch line17_1188)))) (stitch (stitch (ofBatch line17_1192) (stitch (ofBatch line17_1196) (ofBatch line17_1200))) (stitch (ofBatch line17_1204) (stitch (ofBatch line17_1208) (ofBatch line17_1212)))))

#print axioms SunPack.check17_20
end SunPack
