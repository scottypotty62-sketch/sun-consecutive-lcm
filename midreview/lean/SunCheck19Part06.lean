import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_436 : batch plan19 436 3 = true := by decide +kernel
private theorem line19_439 : batch plan19 439 3 = true := by decide +kernel
private theorem line19_442 : batch plan19 442 3 = true := by decide +kernel
private theorem line19_445 : batch plan19 445 3 = true := by decide +kernel
private theorem line19_448 : batch plan19 448 3 = true := by decide +kernel
private theorem line19_451 : batch plan19 451 3 = true := by decide +kernel
private theorem line19_454 : batch plan19 454 3 = true := by decide +kernel
private theorem line19_457 : batch plan19 457 3 = true := by decide +kernel
private theorem line19_460 : batch plan19 460 3 = true := by decide +kernel
private theorem line19_463 : batch plan19 463 3 = true := by decide +kernel
private theorem line19_466 : batch plan19 466 3 = true := by decide +kernel
private theorem line19_469 : batch plan19 469 3 = true := by decide +kernel

theorem check19_6 : RangeOK plan19 436 472 :=
  (stitch (stitch (stitch (ofBatch line19_436) (stitch (ofBatch line19_439) (ofBatch line19_442))) (stitch (ofBatch line19_445) (stitch (ofBatch line19_448) (ofBatch line19_451)))) (stitch (stitch (ofBatch line19_454) (stitch (ofBatch line19_457) (ofBatch line19_460))) (stitch (ofBatch line19_463) (stitch (ofBatch line19_466) (ofBatch line19_469)))))

#print axioms SunPack.check19_6
end SunPack
