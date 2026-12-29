import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_592 : batch plan18 592 4 = true := by decide +kernel
private theorem line18_596 : batch plan18 596 4 = true := by decide +kernel
private theorem line18_600 : batch plan18 600 4 = true := by decide +kernel
private theorem line18_604 : batch plan18 604 4 = true := by decide +kernel
private theorem line18_608 : batch plan18 608 4 = true := by decide +kernel
private theorem line18_612 : batch plan18 612 4 = true := by decide +kernel
private theorem line18_616 : batch plan18 616 4 = true := by decide +kernel
private theorem line18_620 : batch plan18 620 4 = true := by decide +kernel
private theorem line18_624 : batch plan18 624 4 = true := by decide +kernel
private theorem line18_628 : batch plan18 628 4 = true := by decide +kernel
private theorem line18_632 : batch plan18 632 4 = true := by decide +kernel
private theorem line18_636 : batch plan18 636 4 = true := by decide +kernel

theorem check18_8 : RangeOK plan18 592 640 :=
  (stitch (stitch (stitch (ofBatch line18_592) (stitch (ofBatch line18_596) (ofBatch line18_600))) (stitch (ofBatch line18_604) (stitch (ofBatch line18_608) (ofBatch line18_612)))) (stitch (stitch (ofBatch line18_616) (stitch (ofBatch line18_620) (ofBatch line18_624))) (stitch (ofBatch line18_628) (stitch (ofBatch line18_632) (ofBatch line18_636)))))

#print axioms SunPack.check18_8
end SunPack
