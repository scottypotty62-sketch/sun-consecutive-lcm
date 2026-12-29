import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_256 : batch plan23 256 4 = true := by decide +kernel
private theorem line23_260 : batch plan23 260 4 = true := by decide +kernel
private theorem line23_264 : batch plan23 264 4 = true := by decide +kernel
private theorem line23_268 : batch plan23 268 4 = true := by decide +kernel
private theorem line23_272 : batch plan23 272 4 = true := by decide +kernel
private theorem line23_276 : batch plan23 276 4 = true := by decide +kernel
private theorem line23_280 : batch plan23 280 4 = true := by decide +kernel
private theorem line23_284 : batch plan23 284 4 = true := by decide +kernel
private theorem line23_288 : batch plan23 288 4 = true := by decide +kernel
private theorem line23_292 : batch plan23 292 4 = true := by decide +kernel
private theorem line23_296 : batch plan23 296 4 = true := by decide +kernel
private theorem line23_300 : batch plan23 300 4 = true := by decide +kernel

theorem check23_1 : RangeOK plan23 256 304 :=
  (stitch (stitch (stitch (ofBatch line23_256) (stitch (ofBatch line23_260) (ofBatch line23_264))) (stitch (ofBatch line23_268) (stitch (ofBatch line23_272) (ofBatch line23_276)))) (stitch (stitch (ofBatch line23_280) (stitch (ofBatch line23_284) (ofBatch line23_288))) (stitch (ofBatch line23_292) (stitch (ofBatch line23_296) (ofBatch line23_300)))))

#print axioms SunPack.check23_1
end SunPack
