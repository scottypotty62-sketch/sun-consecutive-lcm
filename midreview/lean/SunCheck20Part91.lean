import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3840 : batch thin20 3840 4 = true := by decide +kernel
private theorem line20_3844 : batch thin20 3844 4 = true := by decide +kernel
private theorem line20_3848 : batch thin20 3848 4 = true := by decide +kernel
private theorem line20_3852 : batch thin20 3852 4 = true := by decide +kernel
private theorem line20_3856 : batch thin20 3856 4 = true := by decide +kernel
private theorem line20_3860 : batch thin20 3860 4 = true := by decide +kernel
private theorem line20_3864 : batch thin20 3864 4 = true := by decide +kernel
private theorem line20_3868 : batch thin20 3868 4 = true := by decide +kernel
private theorem line20_3872 : batch thin20 3872 4 = true := by decide +kernel
private theorem line20_3876 : batch thin20 3876 4 = true := by decide +kernel

theorem check20_91 : RangeOK thin20 3840 3880 :=
  (stitch (stitch (stitch (ofBatch line20_3840) (ofBatch line20_3844)) (stitch (ofBatch line20_3848) (stitch (ofBatch line20_3852) (ofBatch line20_3856)))) (stitch (stitch (ofBatch line20_3860) (ofBatch line20_3864)) (stitch (ofBatch line20_3868) (stitch (ofBatch line20_3872) (ofBatch line20_3876)))))

#print axioms SunPack.check20_91
end SunPack
