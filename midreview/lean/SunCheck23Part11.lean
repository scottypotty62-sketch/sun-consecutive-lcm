import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_736 : batch plan23 736 4 = true := by decide +kernel
private theorem line23_740 : batch plan23 740 4 = true := by decide +kernel
private theorem line23_744 : batch plan23 744 4 = true := by decide +kernel
private theorem line23_748 : batch plan23 748 4 = true := by decide +kernel
private theorem line23_752 : batch plan23 752 4 = true := by decide +kernel
private theorem line23_756 : batch plan23 756 4 = true := by decide +kernel
private theorem line23_760 : batch plan23 760 4 = true := by decide +kernel
private theorem line23_764 : batch plan23 764 4 = true := by decide +kernel
private theorem line23_768 : batch plan23 768 4 = true := by decide +kernel
private theorem line23_772 : batch plan23 772 4 = true := by decide +kernel
private theorem line23_776 : batch plan23 776 4 = true := by decide +kernel
private theorem line23_780 : batch plan23 780 4 = true := by decide +kernel

theorem check23_11 : RangeOK plan23 736 784 :=
  (stitch (stitch (stitch (ofBatch line23_736) (stitch (ofBatch line23_740) (ofBatch line23_744))) (stitch (ofBatch line23_748) (stitch (ofBatch line23_752) (ofBatch line23_756)))) (stitch (stitch (ofBatch line23_760) (stitch (ofBatch line23_764) (ofBatch line23_768))) (stitch (ofBatch line23_772) (stitch (ofBatch line23_776) (ofBatch line23_780)))))

#print axioms SunPack.check23_11
end SunPack
