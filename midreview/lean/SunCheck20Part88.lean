import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3720 : batch thin20 3720 4 = true := by decide +kernel
private theorem line20_3724 : batch thin20 3724 4 = true := by decide +kernel
private theorem line20_3728 : batch thin20 3728 4 = true := by decide +kernel
private theorem line20_3732 : batch thin20 3732 4 = true := by decide +kernel
private theorem line20_3736 : batch thin20 3736 4 = true := by decide +kernel
private theorem line20_3740 : batch thin20 3740 4 = true := by decide +kernel
private theorem line20_3744 : batch thin20 3744 4 = true := by decide +kernel
private theorem line20_3748 : batch thin20 3748 4 = true := by decide +kernel
private theorem line20_3752 : batch thin20 3752 4 = true := by decide +kernel
private theorem line20_3756 : batch thin20 3756 4 = true := by decide +kernel

theorem check20_88 : RangeOK thin20 3720 3760 :=
  (stitch (stitch (stitch (ofBatch line20_3720) (ofBatch line20_3724)) (stitch (ofBatch line20_3728) (stitch (ofBatch line20_3732) (ofBatch line20_3736)))) (stitch (stitch (ofBatch line20_3740) (ofBatch line20_3744)) (stitch (ofBatch line20_3748) (stitch (ofBatch line20_3752) (ofBatch line20_3756)))))

#print axioms SunPack.check20_88
end SunPack
