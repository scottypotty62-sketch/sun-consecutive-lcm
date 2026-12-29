import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1216 : batch plan17 1216 4 = true := by decide +kernel
private theorem line17_1220 : batch plan17 1220 4 = true := by decide +kernel
private theorem line17_1224 : batch plan17 1224 4 = true := by decide +kernel
private theorem line17_1228 : batch plan17 1228 4 = true := by decide +kernel
private theorem line17_1232 : batch plan17 1232 4 = true := by decide +kernel
private theorem line17_1236 : batch plan17 1236 4 = true := by decide +kernel
private theorem line17_1240 : batch plan17 1240 4 = true := by decide +kernel
private theorem line17_1244 : batch plan17 1244 4 = true := by decide +kernel
private theorem line17_1248 : batch plan17 1248 4 = true := by decide +kernel
private theorem line17_1252 : batch plan17 1252 4 = true := by decide +kernel
private theorem line17_1256 : batch plan17 1256 4 = true := by decide +kernel
private theorem line17_1260 : batch plan17 1260 4 = true := by decide +kernel

theorem check17_21 : RangeOK plan17 1216 1264 :=
  (stitch (stitch (stitch (ofBatch line17_1216) (stitch (ofBatch line17_1220) (ofBatch line17_1224))) (stitch (ofBatch line17_1228) (stitch (ofBatch line17_1232) (ofBatch line17_1236)))) (stitch (stitch (ofBatch line17_1240) (stitch (ofBatch line17_1244) (ofBatch line17_1248))) (stitch (ofBatch line17_1252) (stitch (ofBatch line17_1256) (ofBatch line17_1260)))))

#print axioms SunPack.check17_21
end SunPack
