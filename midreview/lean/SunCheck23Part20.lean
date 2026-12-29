import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1168 : batch plan23 1168 4 = true := by decide +kernel
private theorem line23_1172 : batch plan23 1172 4 = true := by decide +kernel
private theorem line23_1176 : batch plan23 1176 4 = true := by decide +kernel
private theorem line23_1180 : batch plan23 1180 4 = true := by decide +kernel
private theorem line23_1184 : batch plan23 1184 4 = true := by decide +kernel
private theorem line23_1188 : batch plan23 1188 4 = true := by decide +kernel
private theorem line23_1192 : batch plan23 1192 4 = true := by decide +kernel
private theorem line23_1196 : batch plan23 1196 4 = true := by decide +kernel
private theorem line23_1200 : batch plan23 1200 4 = true := by decide +kernel
private theorem line23_1204 : batch plan23 1204 4 = true := by decide +kernel
private theorem line23_1208 : batch plan23 1208 4 = true := by decide +kernel
private theorem line23_1212 : batch plan23 1212 4 = true := by decide +kernel

theorem check23_20 : RangeOK plan23 1168 1216 :=
  (stitch (stitch (stitch (ofBatch line23_1168) (stitch (ofBatch line23_1172) (ofBatch line23_1176))) (stitch (ofBatch line23_1180) (stitch (ofBatch line23_1184) (ofBatch line23_1188)))) (stitch (stitch (ofBatch line23_1192) (stitch (ofBatch line23_1196) (ofBatch line23_1200))) (stitch (ofBatch line23_1204) (stitch (ofBatch line23_1208) (ofBatch line23_1212)))))

#print axioms SunPack.check23_20
end SunPack
