import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_652 : batch plan19 652 3 = true := by decide +kernel
private theorem line19_655 : batch plan19 655 3 = true := by decide +kernel
private theorem line19_658 : batch plan19 658 3 = true := by decide +kernel
private theorem line19_661 : batch plan19 661 3 = true := by decide +kernel
private theorem line19_664 : batch plan19 664 3 = true := by decide +kernel
private theorem line19_667 : batch plan19 667 3 = true := by decide +kernel
private theorem line19_670 : batch plan19 670 3 = true := by decide +kernel
private theorem line19_673 : batch plan19 673 3 = true := by decide +kernel
private theorem line19_676 : batch plan19 676 3 = true := by decide +kernel
private theorem line19_679 : batch plan19 679 3 = true := by decide +kernel
private theorem line19_682 : batch plan19 682 3 = true := by decide +kernel
private theorem line19_685 : batch plan19 685 3 = true := by decide +kernel

theorem check19_12 : RangeOK plan19 652 688 :=
  (stitch (stitch (stitch (ofBatch line19_652) (stitch (ofBatch line19_655) (ofBatch line19_658))) (stitch (ofBatch line19_661) (stitch (ofBatch line19_664) (ofBatch line19_667)))) (stitch (stitch (ofBatch line19_670) (stitch (ofBatch line19_673) (ofBatch line19_676))) (stitch (ofBatch line19_679) (stitch (ofBatch line19_682) (ofBatch line19_685)))))

#print axioms SunPack.check19_12
end SunPack
