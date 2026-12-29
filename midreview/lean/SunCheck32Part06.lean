import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_752 : batch plan32 752 4 = true := by decide +kernel
private theorem line32_756 : batch plan32 756 4 = true := by decide +kernel
private theorem line32_760 : batch plan32 760 4 = true := by decide +kernel
private theorem line32_764 : batch plan32 764 4 = true := by decide +kernel
private theorem line32_768 : batch plan32 768 4 = true := by decide +kernel
private theorem line32_772 : batch plan32 772 4 = true := by decide +kernel
private theorem line32_776 : batch plan32 776 4 = true := by decide +kernel
private theorem line32_780 : batch plan32 780 4 = true := by decide +kernel
private theorem line32_784 : batch plan32 784 4 = true := by decide +kernel
private theorem line32_788 : batch plan32 788 4 = true := by decide +kernel
private theorem line32_792 : batch plan32 792 4 = true := by decide +kernel
private theorem line32_796 : batch plan32 796 4 = true := by decide +kernel

theorem check32_6 : RangeOK plan32 752 800 :=
  (stitch (stitch (stitch (ofBatch line32_752) (stitch (ofBatch line32_756) (ofBatch line32_760))) (stitch (ofBatch line32_764) (stitch (ofBatch line32_768) (ofBatch line32_772)))) (stitch (stitch (ofBatch line32_776) (stitch (ofBatch line32_780) (ofBatch line32_784))) (stitch (ofBatch line32_788) (stitch (ofBatch line32_792) (ofBatch line32_796)))))

#print axioms SunPack.check32_6
end SunPack
