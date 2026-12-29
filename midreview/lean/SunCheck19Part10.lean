import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_580 : batch plan19 580 3 = true := by decide +kernel
private theorem line19_583 : batch plan19 583 3 = true := by decide +kernel
private theorem line19_586 : batch plan19 586 3 = true := by decide +kernel
private theorem line19_589 : batch plan19 589 3 = true := by decide +kernel
private theorem line19_592 : batch plan19 592 3 = true := by decide +kernel
private theorem line19_595 : batch plan19 595 3 = true := by decide +kernel
private theorem line19_598 : batch plan19 598 3 = true := by decide +kernel
private theorem line19_601 : batch plan19 601 3 = true := by decide +kernel
private theorem line19_604 : batch plan19 604 3 = true := by decide +kernel
private theorem line19_607 : batch plan19 607 3 = true := by decide +kernel
private theorem line19_610 : batch plan19 610 3 = true := by decide +kernel
private theorem line19_613 : batch plan19 613 3 = true := by decide +kernel

theorem check19_10 : RangeOK plan19 580 616 :=
  (stitch (stitch (stitch (ofBatch line19_580) (stitch (ofBatch line19_583) (ofBatch line19_586))) (stitch (ofBatch line19_589) (stitch (ofBatch line19_592) (ofBatch line19_595)))) (stitch (stitch (ofBatch line19_598) (stitch (ofBatch line19_601) (ofBatch line19_604))) (stitch (ofBatch line19_607) (stitch (ofBatch line19_610) (ofBatch line19_613)))))

#print axioms SunPack.check19_10
end SunPack
