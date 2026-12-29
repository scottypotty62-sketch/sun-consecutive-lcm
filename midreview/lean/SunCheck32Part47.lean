import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2720 : batch plan32 2720 4 = true := by decide +kernel
private theorem line32_2724 : batch plan32 2724 4 = true := by decide +kernel
private theorem line32_2728 : batch plan32 2728 4 = true := by decide +kernel
private theorem line32_2732 : batch plan32 2732 4 = true := by decide +kernel
private theorem line32_2736 : batch plan32 2736 4 = true := by decide +kernel
private theorem line32_2740 : batch plan32 2740 4 = true := by decide +kernel
private theorem line32_2744 : batch plan32 2744 4 = true := by decide +kernel
private theorem line32_2748 : batch plan32 2748 4 = true := by decide +kernel
private theorem line32_2752 : batch plan32 2752 4 = true := by decide +kernel
private theorem line32_2756 : batch plan32 2756 4 = true := by decide +kernel
private theorem line32_2760 : batch plan32 2760 4 = true := by decide +kernel
private theorem line32_2764 : batch plan32 2764 4 = true := by decide +kernel

theorem check32_47 : RangeOK plan32 2720 2768 :=
  (stitch (stitch (stitch (ofBatch line32_2720) (stitch (ofBatch line32_2724) (ofBatch line32_2728))) (stitch (ofBatch line32_2732) (stitch (ofBatch line32_2736) (ofBatch line32_2740)))) (stitch (stitch (ofBatch line32_2744) (stitch (ofBatch line32_2748) (ofBatch line32_2752))) (stitch (ofBatch line32_2756) (stitch (ofBatch line32_2760) (ofBatch line32_2764)))))

#print axioms SunPack.check32_47
end SunPack
