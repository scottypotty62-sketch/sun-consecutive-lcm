import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1192 : batch plan19 1192 3 = true := by decide +kernel
private theorem line19_1195 : batch plan19 1195 3 = true := by decide +kernel
private theorem line19_1198 : batch plan19 1198 3 = true := by decide +kernel
private theorem line19_1201 : batch plan19 1201 3 = true := by decide +kernel
private theorem line19_1204 : batch plan19 1204 3 = true := by decide +kernel
private theorem line19_1207 : batch plan19 1207 3 = true := by decide +kernel
private theorem line19_1210 : batch plan19 1210 3 = true := by decide +kernel
private theorem line19_1213 : batch plan19 1213 3 = true := by decide +kernel
private theorem line19_1216 : batch plan19 1216 3 = true := by decide +kernel
private theorem line19_1219 : batch plan19 1219 3 = true := by decide +kernel
private theorem line19_1222 : batch plan19 1222 3 = true := by decide +kernel
private theorem line19_1225 : batch plan19 1225 3 = true := by decide +kernel

theorem check19_27 : RangeOK plan19 1192 1228 :=
  (stitch (stitch (stitch (ofBatch line19_1192) (stitch (ofBatch line19_1195) (ofBatch line19_1198))) (stitch (ofBatch line19_1201) (stitch (ofBatch line19_1204) (ofBatch line19_1207)))) (stitch (stitch (ofBatch line19_1210) (stitch (ofBatch line19_1213) (ofBatch line19_1216))) (stitch (ofBatch line19_1219) (stitch (ofBatch line19_1222) (ofBatch line19_1225)))))

#print axioms SunPack.check19_27
end SunPack
