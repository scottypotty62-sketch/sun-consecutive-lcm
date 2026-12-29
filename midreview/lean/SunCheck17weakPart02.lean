import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_304 : batch plan17weak 304 4 = true := by decide +kernel
private theorem line17weak_308 : batch plan17weak 308 4 = true := by decide +kernel
private theorem line17weak_312 : batch plan17weak 312 4 = true := by decide +kernel
private theorem line17weak_316 : batch plan17weak 316 4 = true := by decide +kernel
private theorem line17weak_320 : batch plan17weak 320 4 = true := by decide +kernel
private theorem line17weak_324 : batch plan17weak 324 4 = true := by decide +kernel
private theorem line17weak_328 : batch plan17weak 328 4 = true := by decide +kernel
private theorem line17weak_332 : batch plan17weak 332 4 = true := by decide +kernel
private theorem line17weak_336 : batch plan17weak 336 4 = true := by decide +kernel
private theorem line17weak_340 : batch plan17weak 340 4 = true := by decide +kernel
private theorem line17weak_344 : batch plan17weak 344 4 = true := by decide +kernel
private theorem line17weak_348 : batch plan17weak 348 4 = true := by decide +kernel

theorem check17weak_2 : RangeOK plan17weak 304 352 :=
  (stitch (stitch (stitch (ofBatch line17weak_304) (stitch (ofBatch line17weak_308) (ofBatch line17weak_312))) (stitch (ofBatch line17weak_316) (stitch (ofBatch line17weak_320) (ofBatch line17weak_324)))) (stitch (stitch (ofBatch line17weak_328) (stitch (ofBatch line17weak_332) (ofBatch line17weak_336))) (stitch (ofBatch line17weak_340) (stitch (ofBatch line17weak_344) (ofBatch line17weak_348)))))

#print axioms SunPack.check17weak_2
end SunPack
