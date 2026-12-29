import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2760 : batch thin20 2760 4 = true := by decide +kernel
private theorem line20_2764 : batch thin20 2764 4 = true := by decide +kernel
private theorem line20_2768 : batch thin20 2768 4 = true := by decide +kernel
private theorem line20_2772 : batch thin20 2772 4 = true := by decide +kernel
private theorem line20_2776 : batch thin20 2776 4 = true := by decide +kernel
private theorem line20_2780 : batch thin20 2780 4 = true := by decide +kernel
private theorem line20_2784 : batch thin20 2784 4 = true := by decide +kernel
private theorem line20_2788 : batch thin20 2788 4 = true := by decide +kernel
private theorem line20_2792 : batch thin20 2792 4 = true := by decide +kernel
private theorem line20_2796 : batch thin20 2796 4 = true := by decide +kernel

theorem check20_64 : RangeOK thin20 2760 2800 :=
  (stitch (stitch (stitch (ofBatch line20_2760) (ofBatch line20_2764)) (stitch (ofBatch line20_2768) (stitch (ofBatch line20_2772) (ofBatch line20_2776)))) (stitch (stitch (ofBatch line20_2780) (ofBatch line20_2784)) (stitch (ofBatch line20_2788) (stitch (ofBatch line20_2792) (ofBatch line20_2796)))))

#print axioms SunPack.check20_64
end SunPack
