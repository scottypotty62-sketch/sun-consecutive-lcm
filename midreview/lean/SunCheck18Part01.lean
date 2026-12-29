import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_256 : batch plan18 256 4 = true := by decide +kernel
private theorem line18_260 : batch plan18 260 4 = true := by decide +kernel
private theorem line18_264 : batch plan18 264 4 = true := by decide +kernel
private theorem line18_268 : batch plan18 268 4 = true := by decide +kernel
private theorem line18_272 : batch plan18 272 4 = true := by decide +kernel
private theorem line18_276 : batch plan18 276 4 = true := by decide +kernel
private theorem line18_280 : batch plan18 280 4 = true := by decide +kernel
private theorem line18_284 : batch plan18 284 4 = true := by decide +kernel
private theorem line18_288 : batch plan18 288 4 = true := by decide +kernel
private theorem line18_292 : batch plan18 292 4 = true := by decide +kernel
private theorem line18_296 : batch plan18 296 4 = true := by decide +kernel
private theorem line18_300 : batch plan18 300 4 = true := by decide +kernel

theorem check18_1 : RangeOK plan18 256 304 :=
  (stitch (stitch (stitch (ofBatch line18_256) (stitch (ofBatch line18_260) (ofBatch line18_264))) (stitch (ofBatch line18_268) (stitch (ofBatch line18_272) (ofBatch line18_276)))) (stitch (stitch (ofBatch line18_280) (stitch (ofBatch line18_284) (ofBatch line18_288))) (stitch (ofBatch line18_292) (stitch (ofBatch line18_296) (ofBatch line18_300)))))

#print axioms SunPack.check18_1
end SunPack
