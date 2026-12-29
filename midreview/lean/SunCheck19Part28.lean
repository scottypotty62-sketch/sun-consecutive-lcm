import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1228 : batch plan19 1228 3 = true := by decide +kernel
private theorem line19_1231 : batch plan19 1231 3 = true := by decide +kernel
private theorem line19_1234 : batch plan19 1234 3 = true := by decide +kernel
private theorem line19_1237 : batch plan19 1237 3 = true := by decide +kernel
private theorem line19_1240 : batch plan19 1240 3 = true := by decide +kernel
private theorem line19_1243 : batch plan19 1243 3 = true := by decide +kernel
private theorem line19_1246 : batch plan19 1246 3 = true := by decide +kernel
private theorem line19_1249 : batch plan19 1249 3 = true := by decide +kernel
private theorem line19_1252 : batch plan19 1252 3 = true := by decide +kernel
private theorem line19_1255 : batch plan19 1255 3 = true := by decide +kernel
private theorem line19_1258 : batch plan19 1258 3 = true := by decide +kernel
private theorem line19_1261 : batch plan19 1261 3 = true := by decide +kernel

theorem check19_28 : RangeOK plan19 1228 1264 :=
  (stitch (stitch (stitch (ofBatch line19_1228) (stitch (ofBatch line19_1231) (ofBatch line19_1234))) (stitch (ofBatch line19_1237) (stitch (ofBatch line19_1240) (ofBatch line19_1243)))) (stitch (stitch (ofBatch line19_1246) (stitch (ofBatch line19_1249) (ofBatch line19_1252))) (stitch (ofBatch line19_1255) (stitch (ofBatch line19_1258) (ofBatch line19_1261)))))

#print axioms SunPack.check19_28
end SunPack
