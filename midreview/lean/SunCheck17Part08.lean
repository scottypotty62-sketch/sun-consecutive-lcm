import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_592 : batch plan17 592 4 = true := by decide +kernel
private theorem line17_596 : batch plan17 596 4 = true := by decide +kernel
private theorem line17_600 : batch plan17 600 4 = true := by decide +kernel
private theorem line17_604 : batch plan17 604 4 = true := by decide +kernel
private theorem line17_608 : batch plan17 608 4 = true := by decide +kernel
private theorem line17_612 : batch plan17 612 4 = true := by decide +kernel
private theorem line17_616 : batch plan17 616 4 = true := by decide +kernel
private theorem line17_620 : batch plan17 620 4 = true := by decide +kernel
private theorem line17_624 : batch plan17 624 4 = true := by decide +kernel
private theorem line17_628 : batch plan17 628 4 = true := by decide +kernel
private theorem line17_632 : batch plan17 632 4 = true := by decide +kernel
private theorem line17_636 : batch plan17 636 4 = true := by decide +kernel

theorem check17_8 : RangeOK plan17 592 640 :=
  (stitch (stitch (stitch (ofBatch line17_592) (stitch (ofBatch line17_596) (ofBatch line17_600))) (stitch (ofBatch line17_604) (stitch (ofBatch line17_608) (ofBatch line17_612)))) (stitch (stitch (ofBatch line17_616) (stitch (ofBatch line17_620) (ofBatch line17_624))) (stitch (ofBatch line17_628) (stitch (ofBatch line17_632) (ofBatch line17_636)))))

#print axioms SunPack.check17_8
end SunPack
