import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_832 : batch plan18 832 4 = true := by decide +kernel
private theorem line18_836 : batch plan18 836 4 = true := by decide +kernel
private theorem line18_840 : batch plan18 840 4 = true := by decide +kernel
private theorem line18_844 : batch plan18 844 4 = true := by decide +kernel
private theorem line18_848 : batch plan18 848 4 = true := by decide +kernel
private theorem line18_852 : batch plan18 852 4 = true := by decide +kernel
private theorem line18_856 : batch plan18 856 4 = true := by decide +kernel
private theorem line18_860 : batch plan18 860 4 = true := by decide +kernel
private theorem line18_864 : batch plan18 864 4 = true := by decide +kernel
private theorem line18_868 : batch plan18 868 4 = true := by decide +kernel
private theorem line18_872 : batch plan18 872 4 = true := by decide +kernel
private theorem line18_876 : batch plan18 876 4 = true := by decide +kernel

theorem check18_13 : RangeOK plan18 832 880 :=
  (stitch (stitch (stitch (ofBatch line18_832) (stitch (ofBatch line18_836) (ofBatch line18_840))) (stitch (ofBatch line18_844) (stitch (ofBatch line18_848) (ofBatch line18_852)))) (stitch (stitch (ofBatch line18_856) (stitch (ofBatch line18_860) (ofBatch line18_864))) (stitch (ofBatch line18_868) (stitch (ofBatch line18_872) (ofBatch line18_876)))))

#print axioms SunPack.check18_13
end SunPack
