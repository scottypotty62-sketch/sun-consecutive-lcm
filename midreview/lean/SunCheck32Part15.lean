import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1184 : batch plan32 1184 4 = true := by decide +kernel
private theorem line32_1188 : batch plan32 1188 4 = true := by decide +kernel
private theorem line32_1192 : batch plan32 1192 4 = true := by decide +kernel
private theorem line32_1196 : batch plan32 1196 4 = true := by decide +kernel
private theorem line32_1200 : batch plan32 1200 4 = true := by decide +kernel
private theorem line32_1204 : batch plan32 1204 4 = true := by decide +kernel
private theorem line32_1208 : batch plan32 1208 4 = true := by decide +kernel
private theorem line32_1212 : batch plan32 1212 4 = true := by decide +kernel
private theorem line32_1216 : batch plan32 1216 4 = true := by decide +kernel
private theorem line32_1220 : batch plan32 1220 4 = true := by decide +kernel
private theorem line32_1224 : batch plan32 1224 4 = true := by decide +kernel
private theorem line32_1228 : batch plan32 1228 4 = true := by decide +kernel

theorem check32_15 : RangeOK plan32 1184 1232 :=
  (stitch (stitch (stitch (ofBatch line32_1184) (stitch (ofBatch line32_1188) (ofBatch line32_1192))) (stitch (ofBatch line32_1196) (stitch (ofBatch line32_1200) (ofBatch line32_1204)))) (stitch (stitch (ofBatch line32_1208) (stitch (ofBatch line32_1212) (ofBatch line32_1216))) (stitch (ofBatch line32_1220) (stitch (ofBatch line32_1224) (ofBatch line32_1228)))))

#print axioms SunPack.check32_15
end SunPack
