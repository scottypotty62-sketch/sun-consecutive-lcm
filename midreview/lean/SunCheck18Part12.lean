import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_784 : batch plan18 784 4 = true := by decide +kernel
private theorem line18_788 : batch plan18 788 4 = true := by decide +kernel
private theorem line18_792 : batch plan18 792 4 = true := by decide +kernel
private theorem line18_796 : batch plan18 796 4 = true := by decide +kernel
private theorem line18_800 : batch plan18 800 4 = true := by decide +kernel
private theorem line18_804 : batch plan18 804 4 = true := by decide +kernel
private theorem line18_808 : batch plan18 808 4 = true := by decide +kernel
private theorem line18_812 : batch plan18 812 4 = true := by decide +kernel
private theorem line18_816 : batch plan18 816 4 = true := by decide +kernel
private theorem line18_820 : batch plan18 820 4 = true := by decide +kernel
private theorem line18_824 : batch plan18 824 4 = true := by decide +kernel
private theorem line18_828 : batch plan18 828 4 = true := by decide +kernel

theorem check18_12 : RangeOK plan18 784 832 :=
  (stitch (stitch (stitch (ofBatch line18_784) (stitch (ofBatch line18_788) (ofBatch line18_792))) (stitch (ofBatch line18_796) (stitch (ofBatch line18_800) (ofBatch line18_804)))) (stitch (stitch (ofBatch line18_808) (stitch (ofBatch line18_812) (ofBatch line18_816))) (stitch (ofBatch line18_820) (stitch (ofBatch line18_824) (ofBatch line18_828)))))

#print axioms SunPack.check18_12
end SunPack
