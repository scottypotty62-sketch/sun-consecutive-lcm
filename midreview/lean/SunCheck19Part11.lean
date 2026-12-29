import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_616 : batch plan19 616 3 = true := by decide +kernel
private theorem line19_619 : batch plan19 619 3 = true := by decide +kernel
private theorem line19_622 : batch plan19 622 3 = true := by decide +kernel
private theorem line19_625 : batch plan19 625 3 = true := by decide +kernel
private theorem line19_628 : batch plan19 628 3 = true := by decide +kernel
private theorem line19_631 : batch plan19 631 3 = true := by decide +kernel
private theorem line19_634 : batch plan19 634 3 = true := by decide +kernel
private theorem line19_637 : batch plan19 637 3 = true := by decide +kernel
private theorem line19_640 : batch plan19 640 3 = true := by decide +kernel
private theorem line19_643 : batch plan19 643 3 = true := by decide +kernel
private theorem line19_646 : batch plan19 646 3 = true := by decide +kernel
private theorem line19_649 : batch plan19 649 3 = true := by decide +kernel

theorem check19_11 : RangeOK plan19 616 652 :=
  (stitch (stitch (stitch (ofBatch line19_616) (stitch (ofBatch line19_619) (ofBatch line19_622))) (stitch (ofBatch line19_625) (stitch (ofBatch line19_628) (ofBatch line19_631)))) (stitch (stitch (ofBatch line19_634) (stitch (ofBatch line19_637) (ofBatch line19_640))) (stitch (ofBatch line19_643) (stitch (ofBatch line19_646) (ofBatch line19_649)))))

#print axioms SunPack.check19_11
end SunPack
