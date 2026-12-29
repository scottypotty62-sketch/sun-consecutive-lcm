import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_760 : batch plan19 760 3 = true := by decide +kernel
private theorem line19_763 : batch plan19 763 3 = true := by decide +kernel
private theorem line19_766 : batch plan19 766 3 = true := by decide +kernel
private theorem line19_769 : batch plan19 769 3 = true := by decide +kernel
private theorem line19_772 : batch plan19 772 3 = true := by decide +kernel
private theorem line19_775 : batch plan19 775 3 = true := by decide +kernel
private theorem line19_778 : batch plan19 778 3 = true := by decide +kernel
private theorem line19_781 : batch plan19 781 3 = true := by decide +kernel
private theorem line19_784 : batch plan19 784 3 = true := by decide +kernel
private theorem line19_787 : batch plan19 787 3 = true := by decide +kernel
private theorem line19_790 : batch plan19 790 3 = true := by decide +kernel
private theorem line19_793 : batch plan19 793 3 = true := by decide +kernel

theorem check19_15 : RangeOK plan19 760 796 :=
  (stitch (stitch (stitch (ofBatch line19_760) (stitch (ofBatch line19_763) (ofBatch line19_766))) (stitch (ofBatch line19_769) (stitch (ofBatch line19_772) (ofBatch line19_775)))) (stitch (stitch (ofBatch line19_778) (stitch (ofBatch line19_781) (ofBatch line19_784))) (stitch (ofBatch line19_787) (stitch (ofBatch line19_790) (ofBatch line19_793)))))

#print axioms SunPack.check19_15
end SunPack
