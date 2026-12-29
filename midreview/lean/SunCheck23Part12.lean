import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_784 : batch plan23 784 4 = true := by decide +kernel
private theorem line23_788 : batch plan23 788 4 = true := by decide +kernel
private theorem line23_792 : batch plan23 792 4 = true := by decide +kernel
private theorem line23_796 : batch plan23 796 4 = true := by decide +kernel
private theorem line23_800 : batch plan23 800 4 = true := by decide +kernel
private theorem line23_804 : batch plan23 804 4 = true := by decide +kernel
private theorem line23_808 : batch plan23 808 4 = true := by decide +kernel
private theorem line23_812 : batch plan23 812 4 = true := by decide +kernel
private theorem line23_816 : batch plan23 816 4 = true := by decide +kernel
private theorem line23_820 : batch plan23 820 4 = true := by decide +kernel
private theorem line23_824 : batch plan23 824 4 = true := by decide +kernel
private theorem line23_828 : batch plan23 828 4 = true := by decide +kernel

theorem check23_12 : RangeOK plan23 784 832 :=
  (stitch (stitch (stitch (ofBatch line23_784) (stitch (ofBatch line23_788) (ofBatch line23_792))) (stitch (ofBatch line23_796) (stitch (ofBatch line23_800) (ofBatch line23_804)))) (stitch (stitch (ofBatch line23_808) (stitch (ofBatch line23_812) (ofBatch line23_816))) (stitch (ofBatch line23_820) (stitch (ofBatch line23_824) (ofBatch line23_828)))))

#print axioms SunPack.check23_12
end SunPack
