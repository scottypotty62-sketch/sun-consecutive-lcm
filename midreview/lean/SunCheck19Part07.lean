import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_472 : batch plan19 472 3 = true := by decide +kernel
private theorem line19_475 : batch plan19 475 3 = true := by decide +kernel
private theorem line19_478 : batch plan19 478 3 = true := by decide +kernel
private theorem line19_481 : batch plan19 481 3 = true := by decide +kernel
private theorem line19_484 : batch plan19 484 3 = true := by decide +kernel
private theorem line19_487 : batch plan19 487 3 = true := by decide +kernel
private theorem line19_490 : batch plan19 490 3 = true := by decide +kernel
private theorem line19_493 : batch plan19 493 3 = true := by decide +kernel
private theorem line19_496 : batch plan19 496 3 = true := by decide +kernel
private theorem line19_499 : batch plan19 499 3 = true := by decide +kernel
private theorem line19_502 : batch plan19 502 3 = true := by decide +kernel
private theorem line19_505 : batch plan19 505 3 = true := by decide +kernel

theorem check19_7 : RangeOK plan19 472 508 :=
  (stitch (stitch (stitch (ofBatch line19_472) (stitch (ofBatch line19_475) (ofBatch line19_478))) (stitch (ofBatch line19_481) (stitch (ofBatch line19_484) (ofBatch line19_487)))) (stitch (stitch (ofBatch line19_490) (stitch (ofBatch line19_493) (ofBatch line19_496))) (stitch (ofBatch line19_499) (stitch (ofBatch line19_502) (ofBatch line19_505)))))

#print axioms SunPack.check19_7
end SunPack
