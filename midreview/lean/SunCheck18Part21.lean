import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1216 : batch plan18 1216 4 = true := by decide +kernel
private theorem line18_1220 : batch plan18 1220 4 = true := by decide +kernel
private theorem line18_1224 : batch plan18 1224 4 = true := by decide +kernel
private theorem line18_1228 : batch plan18 1228 4 = true := by decide +kernel
private theorem line18_1232 : batch plan18 1232 4 = true := by decide +kernel
private theorem line18_1236 : batch plan18 1236 4 = true := by decide +kernel
private theorem line18_1240 : batch plan18 1240 4 = true := by decide +kernel
private theorem line18_1244 : batch plan18 1244 4 = true := by decide +kernel
private theorem line18_1248 : batch plan18 1248 4 = true := by decide +kernel
private theorem line18_1252 : batch plan18 1252 4 = true := by decide +kernel
private theorem line18_1256 : batch plan18 1256 4 = true := by decide +kernel
private theorem line18_1260 : batch plan18 1260 4 = true := by decide +kernel

theorem check18_21 : RangeOK plan18 1216 1264 :=
  (stitch (stitch (stitch (ofBatch line18_1216) (stitch (ofBatch line18_1220) (ofBatch line18_1224))) (stitch (ofBatch line18_1228) (stitch (ofBatch line18_1232) (ofBatch line18_1236)))) (stitch (stitch (ofBatch line18_1240) (stitch (ofBatch line18_1244) (ofBatch line18_1248))) (stitch (ofBatch line18_1252) (stitch (ofBatch line18_1256) (ofBatch line18_1260)))))

#print axioms SunPack.check18_21
end SunPack
