import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1232 : batch plan32 1232 4 = true := by decide +kernel
private theorem line32_1236 : batch plan32 1236 4 = true := by decide +kernel
private theorem line32_1240 : batch plan32 1240 4 = true := by decide +kernel
private theorem line32_1244 : batch plan32 1244 4 = true := by decide +kernel
private theorem line32_1248 : batch plan32 1248 4 = true := by decide +kernel
private theorem line32_1252 : batch plan32 1252 4 = true := by decide +kernel
private theorem line32_1256 : batch plan32 1256 4 = true := by decide +kernel
private theorem line32_1260 : batch plan32 1260 4 = true := by decide +kernel
private theorem line32_1264 : batch plan32 1264 4 = true := by decide +kernel
private theorem line32_1268 : batch plan32 1268 4 = true := by decide +kernel
private theorem line32_1272 : batch plan32 1272 4 = true := by decide +kernel
private theorem line32_1276 : batch plan32 1276 4 = true := by decide +kernel

theorem check32_16 : RangeOK plan32 1232 1280 :=
  (stitch (stitch (stitch (ofBatch line32_1232) (stitch (ofBatch line32_1236) (ofBatch line32_1240))) (stitch (ofBatch line32_1244) (stitch (ofBatch line32_1248) (ofBatch line32_1252)))) (stitch (stitch (ofBatch line32_1256) (stitch (ofBatch line32_1260) (ofBatch line32_1264))) (stitch (ofBatch line32_1268) (stitch (ofBatch line32_1272) (ofBatch line32_1276)))))

#print axioms SunPack.check32_16
end SunPack
