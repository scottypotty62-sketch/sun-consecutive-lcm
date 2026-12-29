import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_304 : batch plan18 304 4 = true := by decide +kernel
private theorem line18_308 : batch plan18 308 4 = true := by decide +kernel
private theorem line18_312 : batch plan18 312 4 = true := by decide +kernel
private theorem line18_316 : batch plan18 316 4 = true := by decide +kernel
private theorem line18_320 : batch plan18 320 4 = true := by decide +kernel
private theorem line18_324 : batch plan18 324 4 = true := by decide +kernel
private theorem line18_328 : batch plan18 328 4 = true := by decide +kernel
private theorem line18_332 : batch plan18 332 4 = true := by decide +kernel
private theorem line18_336 : batch plan18 336 4 = true := by decide +kernel
private theorem line18_340 : batch plan18 340 4 = true := by decide +kernel
private theorem line18_344 : batch plan18 344 4 = true := by decide +kernel
private theorem line18_348 : batch plan18 348 4 = true := by decide +kernel

theorem check18_2 : RangeOK plan18 304 352 :=
  (stitch (stitch (stitch (ofBatch line18_304) (stitch (ofBatch line18_308) (ofBatch line18_312))) (stitch (ofBatch line18_316) (stitch (ofBatch line18_320) (ofBatch line18_324)))) (stitch (stitch (ofBatch line18_328) (stitch (ofBatch line18_332) (ofBatch line18_336))) (stitch (ofBatch line18_340) (stitch (ofBatch line18_344) (ofBatch line18_348)))))

#print axioms SunPack.check18_2
end SunPack
