import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_736 : batch plan17weak 736 4 = true := by decide +kernel
private theorem line17weak_740 : batch plan17weak 740 4 = true := by decide +kernel
private theorem line17weak_744 : batch plan17weak 744 4 = true := by decide +kernel
private theorem line17weak_748 : batch plan17weak 748 4 = true := by decide +kernel
private theorem line17weak_752 : batch plan17weak 752 4 = true := by decide +kernel
private theorem line17weak_756 : batch plan17weak 756 4 = true := by decide +kernel
private theorem line17weak_760 : batch plan17weak 760 4 = true := by decide +kernel
private theorem line17weak_764 : batch plan17weak 764 4 = true := by decide +kernel
private theorem line17weak_768 : batch plan17weak 768 4 = true := by decide +kernel
private theorem line17weak_772 : batch plan17weak 772 4 = true := by decide +kernel
private theorem line17weak_776 : batch plan17weak 776 4 = true := by decide +kernel
private theorem line17weak_780 : batch plan17weak 780 4 = true := by decide +kernel

theorem check17weak_11 : RangeOK plan17weak 736 784 :=
  (stitch (stitch (stitch (ofBatch line17weak_736) (stitch (ofBatch line17weak_740) (ofBatch line17weak_744))) (stitch (ofBatch line17weak_748) (stitch (ofBatch line17weak_752) (ofBatch line17weak_756)))) (stitch (stitch (ofBatch line17weak_760) (stitch (ofBatch line17weak_764) (ofBatch line17weak_768))) (stitch (ofBatch line17weak_772) (stitch (ofBatch line17weak_776) (ofBatch line17weak_780)))))

#print axioms SunPack.check17weak_11
end SunPack
