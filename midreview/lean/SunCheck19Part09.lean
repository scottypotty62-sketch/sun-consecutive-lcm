import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_544 : batch plan19 544 3 = true := by decide +kernel
private theorem line19_547 : batch plan19 547 3 = true := by decide +kernel
private theorem line19_550 : batch plan19 550 3 = true := by decide +kernel
private theorem line19_553 : batch plan19 553 3 = true := by decide +kernel
private theorem line19_556 : batch plan19 556 3 = true := by decide +kernel
private theorem line19_559 : batch plan19 559 3 = true := by decide +kernel
private theorem line19_562 : batch plan19 562 3 = true := by decide +kernel
private theorem line19_565 : batch plan19 565 3 = true := by decide +kernel
private theorem line19_568 : batch plan19 568 3 = true := by decide +kernel
private theorem line19_571 : batch plan19 571 3 = true := by decide +kernel
private theorem line19_574 : batch plan19 574 3 = true := by decide +kernel
private theorem line19_577 : batch plan19 577 3 = true := by decide +kernel

theorem check19_9 : RangeOK plan19 544 580 :=
  (stitch (stitch (stitch (ofBatch line19_544) (stitch (ofBatch line19_547) (ofBatch line19_550))) (stitch (ofBatch line19_553) (stitch (ofBatch line19_556) (ofBatch line19_559)))) (stitch (stitch (ofBatch line19_562) (stitch (ofBatch line19_565) (ofBatch line19_568))) (stitch (ofBatch line19_571) (stitch (ofBatch line19_574) (ofBatch line19_577)))))

#print axioms SunPack.check19_9
end SunPack
