import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_256 : batch plan17 256 4 = true := by decide +kernel
private theorem line17_260 : batch plan17 260 4 = true := by decide +kernel
private theorem line17_264 : batch plan17 264 4 = true := by decide +kernel
private theorem line17_268 : batch plan17 268 4 = true := by decide +kernel
private theorem line17_272 : batch plan17 272 4 = true := by decide +kernel
private theorem line17_276 : batch plan17 276 4 = true := by decide +kernel
private theorem line17_280 : batch plan17 280 4 = true := by decide +kernel
private theorem line17_284 : batch plan17 284 4 = true := by decide +kernel
private theorem line17_288 : batch plan17 288 4 = true := by decide +kernel
private theorem line17_292 : batch plan17 292 4 = true := by decide +kernel
private theorem line17_296 : batch plan17 296 4 = true := by decide +kernel
private theorem line17_300 : batch plan17 300 4 = true := by decide +kernel

theorem check17_1 : RangeOK plan17 256 304 :=
  (stitch (stitch (stitch (ofBatch line17_256) (stitch (ofBatch line17_260) (ofBatch line17_264))) (stitch (ofBatch line17_268) (stitch (ofBatch line17_272) (ofBatch line17_276)))) (stitch (stitch (ofBatch line17_280) (stitch (ofBatch line17_284) (ofBatch line17_288))) (stitch (ofBatch line17_292) (stitch (ofBatch line17_296) (ofBatch line17_300)))))

#print axioms SunPack.check17_1
end SunPack
