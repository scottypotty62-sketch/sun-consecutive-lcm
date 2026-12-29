import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1168 : batch plan18 1168 4 = true := by decide +kernel
private theorem line18_1172 : batch plan18 1172 4 = true := by decide +kernel
private theorem line18_1176 : batch plan18 1176 4 = true := by decide +kernel
private theorem line18_1180 : batch plan18 1180 4 = true := by decide +kernel
private theorem line18_1184 : batch plan18 1184 4 = true := by decide +kernel
private theorem line18_1188 : batch plan18 1188 4 = true := by decide +kernel
private theorem line18_1192 : batch plan18 1192 4 = true := by decide +kernel
private theorem line18_1196 : batch plan18 1196 4 = true := by decide +kernel
private theorem line18_1200 : batch plan18 1200 4 = true := by decide +kernel
private theorem line18_1204 : batch plan18 1204 4 = true := by decide +kernel
private theorem line18_1208 : batch plan18 1208 4 = true := by decide +kernel
private theorem line18_1212 : batch plan18 1212 4 = true := by decide +kernel

theorem check18_20 : RangeOK plan18 1168 1216 :=
  (stitch (stitch (stitch (ofBatch line18_1168) (stitch (ofBatch line18_1172) (ofBatch line18_1176))) (stitch (ofBatch line18_1180) (stitch (ofBatch line18_1184) (ofBatch line18_1188)))) (stitch (stitch (ofBatch line18_1192) (stitch (ofBatch line18_1196) (ofBatch line18_1200))) (stitch (ofBatch line18_1204) (stitch (ofBatch line18_1208) (ofBatch line18_1212)))))

#print axioms SunPack.check18_20
end SunPack
