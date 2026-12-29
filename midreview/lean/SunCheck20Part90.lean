import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3800 : batch thin20 3800 4 = true := by decide +kernel
private theorem line20_3804 : batch thin20 3804 4 = true := by decide +kernel
private theorem line20_3808 : batch thin20 3808 4 = true := by decide +kernel
private theorem line20_3812 : batch thin20 3812 4 = true := by decide +kernel
private theorem line20_3816 : batch thin20 3816 4 = true := by decide +kernel
private theorem line20_3820 : batch thin20 3820 4 = true := by decide +kernel
private theorem line20_3824 : batch thin20 3824 4 = true := by decide +kernel
private theorem line20_3828 : batch thin20 3828 4 = true := by decide +kernel
private theorem line20_3832 : batch thin20 3832 4 = true := by decide +kernel
private theorem line20_3836 : batch thin20 3836 4 = true := by decide +kernel

theorem check20_90 : RangeOK thin20 3800 3840 :=
  (stitch (stitch (stitch (ofBatch line20_3800) (ofBatch line20_3804)) (stitch (ofBatch line20_3808) (stitch (ofBatch line20_3812) (ofBatch line20_3816)))) (stitch (stitch (ofBatch line20_3820) (ofBatch line20_3824)) (stitch (ofBatch line20_3828) (stitch (ofBatch line20_3832) (ofBatch line20_3836)))))

#print axioms SunPack.check20_90
end SunPack
