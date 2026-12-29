import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_784 : batch plan17weak 784 4 = true := by decide +kernel
private theorem line17weak_788 : batch plan17weak 788 4 = true := by decide +kernel
private theorem line17weak_792 : batch plan17weak 792 4 = true := by decide +kernel
private theorem line17weak_796 : batch plan17weak 796 4 = true := by decide +kernel
private theorem line17weak_800 : batch plan17weak 800 4 = true := by decide +kernel
private theorem line17weak_804 : batch plan17weak 804 4 = true := by decide +kernel
private theorem line17weak_808 : batch plan17weak 808 4 = true := by decide +kernel
private theorem line17weak_812 : batch plan17weak 812 4 = true := by decide +kernel
private theorem line17weak_816 : batch plan17weak 816 4 = true := by decide +kernel
private theorem line17weak_820 : batch plan17weak 820 4 = true := by decide +kernel
private theorem line17weak_824 : batch plan17weak 824 4 = true := by decide +kernel
private theorem line17weak_828 : batch plan17weak 828 4 = true := by decide +kernel

theorem check17weak_12 : RangeOK plan17weak 784 832 :=
  (stitch (stitch (stitch (ofBatch line17weak_784) (stitch (ofBatch line17weak_788) (ofBatch line17weak_792))) (stitch (ofBatch line17weak_796) (stitch (ofBatch line17weak_800) (ofBatch line17weak_804)))) (stitch (stitch (ofBatch line17weak_808) (stitch (ofBatch line17weak_812) (ofBatch line17weak_816))) (stitch (ofBatch line17weak_820) (stitch (ofBatch line17weak_824) (ofBatch line17weak_828)))))

#print axioms SunPack.check17weak_12
end SunPack
