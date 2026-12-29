import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_848 : batch plan32 848 4 = true := by decide +kernel
private theorem line32_852 : batch plan32 852 4 = true := by decide +kernel
private theorem line32_856 : batch plan32 856 4 = true := by decide +kernel
private theorem line32_860 : batch plan32 860 4 = true := by decide +kernel
private theorem line32_864 : batch plan32 864 4 = true := by decide +kernel
private theorem line32_868 : batch plan32 868 4 = true := by decide +kernel
private theorem line32_872 : batch plan32 872 4 = true := by decide +kernel
private theorem line32_876 : batch plan32 876 4 = true := by decide +kernel
private theorem line32_880 : batch plan32 880 4 = true := by decide +kernel
private theorem line32_884 : batch plan32 884 4 = true := by decide +kernel
private theorem line32_888 : batch plan32 888 4 = true := by decide +kernel
private theorem line32_892 : batch plan32 892 4 = true := by decide +kernel

theorem check32_8 : RangeOK plan32 848 896 :=
  (stitch (stitch (stitch (ofBatch line32_848) (stitch (ofBatch line32_852) (ofBatch line32_856))) (stitch (ofBatch line32_860) (stitch (ofBatch line32_864) (ofBatch line32_868)))) (stitch (stitch (ofBatch line32_872) (stitch (ofBatch line32_876) (ofBatch line32_880))) (stitch (ofBatch line32_884) (stitch (ofBatch line32_888) (ofBatch line32_892)))))

#print axioms SunPack.check32_8
end SunPack
