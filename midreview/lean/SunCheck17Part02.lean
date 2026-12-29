import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_304 : batch plan17 304 4 = true := by decide +kernel
private theorem line17_308 : batch plan17 308 4 = true := by decide +kernel
private theorem line17_312 : batch plan17 312 4 = true := by decide +kernel
private theorem line17_316 : batch plan17 316 4 = true := by decide +kernel
private theorem line17_320 : batch plan17 320 4 = true := by decide +kernel
private theorem line17_324 : batch plan17 324 4 = true := by decide +kernel
private theorem line17_328 : batch plan17 328 4 = true := by decide +kernel
private theorem line17_332 : batch plan17 332 4 = true := by decide +kernel
private theorem line17_336 : batch plan17 336 4 = true := by decide +kernel
private theorem line17_340 : batch plan17 340 4 = true := by decide +kernel
private theorem line17_344 : batch plan17 344 4 = true := by decide +kernel
private theorem line17_348 : batch plan17 348 4 = true := by decide +kernel

theorem check17_2 : RangeOK plan17 304 352 :=
  (stitch (stitch (stitch (ofBatch line17_304) (stitch (ofBatch line17_308) (ofBatch line17_312))) (stitch (ofBatch line17_316) (stitch (ofBatch line17_320) (ofBatch line17_324)))) (stitch (stitch (ofBatch line17_328) (stitch (ofBatch line17_332) (ofBatch line17_336))) (stitch (ofBatch line17_340) (stitch (ofBatch line17_344) (ofBatch line17_348)))))

#print axioms SunPack.check17_2
end SunPack
