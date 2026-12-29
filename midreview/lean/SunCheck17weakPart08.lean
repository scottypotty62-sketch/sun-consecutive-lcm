import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_592 : batch plan17weak 592 4 = true := by decide +kernel
private theorem line17weak_596 : batch plan17weak 596 4 = true := by decide +kernel
private theorem line17weak_600 : batch plan17weak 600 4 = true := by decide +kernel
private theorem line17weak_604 : batch plan17weak 604 4 = true := by decide +kernel
private theorem line17weak_608 : batch plan17weak 608 4 = true := by decide +kernel
private theorem line17weak_612 : batch plan17weak 612 4 = true := by decide +kernel
private theorem line17weak_616 : batch plan17weak 616 4 = true := by decide +kernel
private theorem line17weak_620 : batch plan17weak 620 4 = true := by decide +kernel
private theorem line17weak_624 : batch plan17weak 624 4 = true := by decide +kernel
private theorem line17weak_628 : batch plan17weak 628 4 = true := by decide +kernel
private theorem line17weak_632 : batch plan17weak 632 4 = true := by decide +kernel
private theorem line17weak_636 : batch plan17weak 636 4 = true := by decide +kernel

theorem check17weak_8 : RangeOK plan17weak 592 640 :=
  (stitch (stitch (stitch (ofBatch line17weak_592) (stitch (ofBatch line17weak_596) (ofBatch line17weak_600))) (stitch (ofBatch line17weak_604) (stitch (ofBatch line17weak_608) (ofBatch line17weak_612)))) (stitch (stitch (ofBatch line17weak_616) (stitch (ofBatch line17weak_620) (ofBatch line17weak_624))) (stitch (ofBatch line17weak_628) (stitch (ofBatch line17weak_632) (ofBatch line17weak_636)))))

#print axioms SunPack.check17weak_8
end SunPack
