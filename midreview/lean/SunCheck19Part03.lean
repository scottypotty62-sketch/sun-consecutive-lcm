import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_328 : batch plan19 328 3 = true := by decide +kernel
private theorem line19_331 : batch plan19 331 3 = true := by decide +kernel
private theorem line19_334 : batch plan19 334 3 = true := by decide +kernel
private theorem line19_337 : batch plan19 337 3 = true := by decide +kernel
private theorem line19_340 : batch plan19 340 3 = true := by decide +kernel
private theorem line19_343 : batch plan19 343 3 = true := by decide +kernel
private theorem line19_346 : batch plan19 346 3 = true := by decide +kernel
private theorem line19_349 : batch plan19 349 3 = true := by decide +kernel
private theorem line19_352 : batch plan19 352 3 = true := by decide +kernel
private theorem line19_355 : batch plan19 355 3 = true := by decide +kernel
private theorem line19_358 : batch plan19 358 3 = true := by decide +kernel
private theorem line19_361 : batch plan19 361 3 = true := by decide +kernel

theorem check19_3 : RangeOK plan19 328 364 :=
  (stitch (stitch (stitch (ofBatch line19_328) (stitch (ofBatch line19_331) (ofBatch line19_334))) (stitch (ofBatch line19_337) (stitch (ofBatch line19_340) (ofBatch line19_343)))) (stitch (stitch (ofBatch line19_346) (stitch (ofBatch line19_349) (ofBatch line19_352))) (stitch (ofBatch line19_355) (stitch (ofBatch line19_358) (ofBatch line19_361)))))

#print axioms SunPack.check19_3
end SunPack
