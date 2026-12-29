import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_784 : batch plan17 784 4 = true := by decide +kernel
private theorem line17_788 : batch plan17 788 4 = true := by decide +kernel
private theorem line17_792 : batch plan17 792 4 = true := by decide +kernel
private theorem line17_796 : batch plan17 796 4 = true := by decide +kernel
private theorem line17_800 : batch plan17 800 4 = true := by decide +kernel
private theorem line17_804 : batch plan17 804 4 = true := by decide +kernel
private theorem line17_808 : batch plan17 808 4 = true := by decide +kernel
private theorem line17_812 : batch plan17 812 4 = true := by decide +kernel
private theorem line17_816 : batch plan17 816 4 = true := by decide +kernel
private theorem line17_820 : batch plan17 820 4 = true := by decide +kernel
private theorem line17_824 : batch plan17 824 4 = true := by decide +kernel
private theorem line17_828 : batch plan17 828 4 = true := by decide +kernel

theorem check17_12 : RangeOK plan17 784 832 :=
  (stitch (stitch (stitch (ofBatch line17_784) (stitch (ofBatch line17_788) (ofBatch line17_792))) (stitch (ofBatch line17_796) (stitch (ofBatch line17_800) (ofBatch line17_804)))) (stitch (stitch (ofBatch line17_808) (stitch (ofBatch line17_812) (ofBatch line17_816))) (stitch (ofBatch line17_820) (stitch (ofBatch line17_824) (ofBatch line17_828)))))

#print axioms SunPack.check17_12
end SunPack
