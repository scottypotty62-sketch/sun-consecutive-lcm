import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_736 : batch plan17 736 4 = true := by decide +kernel
private theorem line17_740 : batch plan17 740 4 = true := by decide +kernel
private theorem line17_744 : batch plan17 744 4 = true := by decide +kernel
private theorem line17_748 : batch plan17 748 4 = true := by decide +kernel
private theorem line17_752 : batch plan17 752 4 = true := by decide +kernel
private theorem line17_756 : batch plan17 756 4 = true := by decide +kernel
private theorem line17_760 : batch plan17 760 4 = true := by decide +kernel
private theorem line17_764 : batch plan17 764 4 = true := by decide +kernel
private theorem line17_768 : batch plan17 768 4 = true := by decide +kernel
private theorem line17_772 : batch plan17 772 4 = true := by decide +kernel
private theorem line17_776 : batch plan17 776 4 = true := by decide +kernel
private theorem line17_780 : batch plan17 780 4 = true := by decide +kernel

theorem check17_11 : RangeOK plan17 736 784 :=
  (stitch (stitch (stitch (ofBatch line17_736) (stitch (ofBatch line17_740) (ofBatch line17_744))) (stitch (ofBatch line17_748) (stitch (ofBatch line17_752) (ofBatch line17_756)))) (stitch (stitch (ofBatch line17_760) (stitch (ofBatch line17_764) (ofBatch line17_768))) (stitch (ofBatch line17_772) (stitch (ofBatch line17_776) (ofBatch line17_780)))))

#print axioms SunPack.check17_11
end SunPack
