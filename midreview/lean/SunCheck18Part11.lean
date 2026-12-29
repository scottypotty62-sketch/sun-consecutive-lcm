import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_736 : batch plan18 736 4 = true := by decide +kernel
private theorem line18_740 : batch plan18 740 4 = true := by decide +kernel
private theorem line18_744 : batch plan18 744 4 = true := by decide +kernel
private theorem line18_748 : batch plan18 748 4 = true := by decide +kernel
private theorem line18_752 : batch plan18 752 4 = true := by decide +kernel
private theorem line18_756 : batch plan18 756 4 = true := by decide +kernel
private theorem line18_760 : batch plan18 760 4 = true := by decide +kernel
private theorem line18_764 : batch plan18 764 4 = true := by decide +kernel
private theorem line18_768 : batch plan18 768 4 = true := by decide +kernel
private theorem line18_772 : batch plan18 772 4 = true := by decide +kernel
private theorem line18_776 : batch plan18 776 4 = true := by decide +kernel
private theorem line18_780 : batch plan18 780 4 = true := by decide +kernel

theorem check18_11 : RangeOK plan18 736 784 :=
  (stitch (stitch (stitch (ofBatch line18_736) (stitch (ofBatch line18_740) (ofBatch line18_744))) (stitch (ofBatch line18_748) (stitch (ofBatch line18_752) (ofBatch line18_756)))) (stitch (stitch (ofBatch line18_760) (stitch (ofBatch line18_764) (ofBatch line18_768))) (stitch (ofBatch line18_772) (stitch (ofBatch line18_776) (ofBatch line18_780)))))

#print axioms SunPack.check18_11
end SunPack
