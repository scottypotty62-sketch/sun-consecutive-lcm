import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_256 : batch plan19 256 3 = true := by decide +kernel
private theorem line19_259 : batch plan19 259 3 = true := by decide +kernel
private theorem line19_262 : batch plan19 262 3 = true := by decide +kernel
private theorem line19_265 : batch plan19 265 3 = true := by decide +kernel
private theorem line19_268 : batch plan19 268 3 = true := by decide +kernel
private theorem line19_271 : batch plan19 271 3 = true := by decide +kernel
private theorem line19_274 : batch plan19 274 3 = true := by decide +kernel
private theorem line19_277 : batch plan19 277 3 = true := by decide +kernel
private theorem line19_280 : batch plan19 280 3 = true := by decide +kernel
private theorem line19_283 : batch plan19 283 3 = true := by decide +kernel
private theorem line19_286 : batch plan19 286 3 = true := by decide +kernel
private theorem line19_289 : batch plan19 289 3 = true := by decide +kernel

theorem check19_1 : RangeOK plan19 256 292 :=
  (stitch (stitch (stitch (ofBatch line19_256) (stitch (ofBatch line19_259) (ofBatch line19_262))) (stitch (ofBatch line19_265) (stitch (ofBatch line19_268) (ofBatch line19_271)))) (stitch (stitch (ofBatch line19_274) (stitch (ofBatch line19_277) (ofBatch line19_280))) (stitch (ofBatch line19_283) (stitch (ofBatch line19_286) (ofBatch line19_289)))))

#print axioms SunPack.check19_1
end SunPack
