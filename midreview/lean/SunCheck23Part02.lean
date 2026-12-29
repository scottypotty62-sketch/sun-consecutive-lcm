import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_304 : batch plan23 304 4 = true := by decide +kernel
private theorem line23_308 : batch plan23 308 4 = true := by decide +kernel
private theorem line23_312 : batch plan23 312 4 = true := by decide +kernel
private theorem line23_316 : batch plan23 316 4 = true := by decide +kernel
private theorem line23_320 : batch plan23 320 4 = true := by decide +kernel
private theorem line23_324 : batch plan23 324 4 = true := by decide +kernel
private theorem line23_328 : batch plan23 328 4 = true := by decide +kernel
private theorem line23_332 : batch plan23 332 4 = true := by decide +kernel
private theorem line23_336 : batch plan23 336 4 = true := by decide +kernel
private theorem line23_340 : batch plan23 340 4 = true := by decide +kernel
private theorem line23_344 : batch plan23 344 4 = true := by decide +kernel
private theorem line23_348 : batch plan23 348 4 = true := by decide +kernel

theorem check23_2 : RangeOK plan23 304 352 :=
  (stitch (stitch (stitch (ofBatch line23_304) (stitch (ofBatch line23_308) (ofBatch line23_312))) (stitch (ofBatch line23_316) (stitch (ofBatch line23_320) (ofBatch line23_324)))) (stitch (stitch (ofBatch line23_328) (stitch (ofBatch line23_332) (ofBatch line23_336))) (stitch (ofBatch line23_340) (stitch (ofBatch line23_344) (ofBatch line23_348)))))

#print axioms SunPack.check23_2
end SunPack
