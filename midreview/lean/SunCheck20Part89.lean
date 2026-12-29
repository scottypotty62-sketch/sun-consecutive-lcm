import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3760 : batch thin20 3760 4 = true := by decide +kernel
private theorem line20_3764 : batch thin20 3764 4 = true := by decide +kernel
private theorem line20_3768 : batch thin20 3768 4 = true := by decide +kernel
private theorem line20_3772 : batch thin20 3772 4 = true := by decide +kernel
private theorem line20_3776 : batch thin20 3776 4 = true := by decide +kernel
private theorem line20_3780 : batch thin20 3780 4 = true := by decide +kernel
private theorem line20_3784 : batch thin20 3784 4 = true := by decide +kernel
private theorem line20_3788 : batch thin20 3788 4 = true := by decide +kernel
private theorem line20_3792 : batch thin20 3792 4 = true := by decide +kernel
private theorem line20_3796 : batch thin20 3796 4 = true := by decide +kernel

theorem check20_89 : RangeOK thin20 3760 3800 :=
  (stitch (stitch (stitch (ofBatch line20_3760) (ofBatch line20_3764)) (stitch (ofBatch line20_3768) (stitch (ofBatch line20_3772) (ofBatch line20_3776)))) (stitch (stitch (ofBatch line20_3780) (ofBatch line20_3784)) (stitch (ofBatch line20_3788) (stitch (ofBatch line20_3792) (ofBatch line20_3796)))))

#print axioms SunPack.check20_89
end SunPack
