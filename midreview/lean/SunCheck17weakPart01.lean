import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_256 : batch plan17weak 256 4 = true := by decide +kernel
private theorem line17weak_260 : batch plan17weak 260 4 = true := by decide +kernel
private theorem line17weak_264 : batch plan17weak 264 4 = true := by decide +kernel
private theorem line17weak_268 : batch plan17weak 268 4 = true := by decide +kernel
private theorem line17weak_272 : batch plan17weak 272 4 = true := by decide +kernel
private theorem line17weak_276 : batch plan17weak 276 4 = true := by decide +kernel
private theorem line17weak_280 : batch plan17weak 280 4 = true := by decide +kernel
private theorem line17weak_284 : batch plan17weak 284 4 = true := by decide +kernel
private theorem line17weak_288 : batch plan17weak 288 4 = true := by decide +kernel
private theorem line17weak_292 : batch plan17weak 292 4 = true := by decide +kernel
private theorem line17weak_296 : batch plan17weak 296 4 = true := by decide +kernel
private theorem line17weak_300 : batch plan17weak 300 4 = true := by decide +kernel

theorem check17weak_1 : RangeOK plan17weak 256 304 :=
  (stitch (stitch (stitch (ofBatch line17weak_256) (stitch (ofBatch line17weak_260) (ofBatch line17weak_264))) (stitch (ofBatch line17weak_268) (stitch (ofBatch line17weak_272) (ofBatch line17weak_276)))) (stitch (stitch (ofBatch line17weak_280) (stitch (ofBatch line17weak_284) (ofBatch line17weak_288))) (stitch (ofBatch line17weak_292) (stitch (ofBatch line17weak_296) (ofBatch line17weak_300)))))

#print axioms SunPack.check17weak_1
end SunPack
