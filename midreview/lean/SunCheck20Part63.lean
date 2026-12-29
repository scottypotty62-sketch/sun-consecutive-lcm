import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2720 : batch thin20 2720 4 = true := by decide +kernel
private theorem line20_2724 : batch thin20 2724 4 = true := by decide +kernel
private theorem line20_2728 : batch thin20 2728 4 = true := by decide +kernel
private theorem line20_2732 : batch thin20 2732 4 = true := by decide +kernel
private theorem line20_2736 : batch thin20 2736 4 = true := by decide +kernel
private theorem line20_2740 : batch thin20 2740 4 = true := by decide +kernel
private theorem line20_2744 : batch thin20 2744 4 = true := by decide +kernel
private theorem line20_2748 : batch thin20 2748 4 = true := by decide +kernel
private theorem line20_2752 : batch thin20 2752 4 = true := by decide +kernel
private theorem line20_2756 : batch thin20 2756 4 = true := by decide +kernel

theorem check20_63 : RangeOK thin20 2720 2760 :=
  (stitch (stitch (stitch (ofBatch line20_2720) (ofBatch line20_2724)) (stitch (ofBatch line20_2728) (stitch (ofBatch line20_2732) (ofBatch line20_2736)))) (stitch (stitch (ofBatch line20_2740) (ofBatch line20_2744)) (stitch (ofBatch line20_2748) (stitch (ofBatch line20_2752) (ofBatch line20_2756)))))

#print axioms SunPack.check20_63
end SunPack
