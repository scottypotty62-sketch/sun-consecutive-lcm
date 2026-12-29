import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_832 : batch plan17 832 4 = true := by decide +kernel
private theorem line17_836 : batch plan17 836 4 = true := by decide +kernel
private theorem line17_840 : batch plan17 840 4 = true := by decide +kernel
private theorem line17_844 : batch plan17 844 4 = true := by decide +kernel
private theorem line17_848 : batch plan17 848 4 = true := by decide +kernel
private theorem line17_852 : batch plan17 852 4 = true := by decide +kernel
private theorem line17_856 : batch plan17 856 4 = true := by decide +kernel
private theorem line17_860 : batch plan17 860 4 = true := by decide +kernel
private theorem line17_864 : batch plan17 864 4 = true := by decide +kernel
private theorem line17_868 : batch plan17 868 4 = true := by decide +kernel
private theorem line17_872 : batch plan17 872 4 = true := by decide +kernel
private theorem line17_876 : batch plan17 876 4 = true := by decide +kernel

theorem check17_13 : RangeOK plan17 832 880 :=
  (stitch (stitch (stitch (ofBatch line17_832) (stitch (ofBatch line17_836) (ofBatch line17_840))) (stitch (ofBatch line17_844) (stitch (ofBatch line17_848) (ofBatch line17_852)))) (stitch (stitch (ofBatch line17_856) (stitch (ofBatch line17_860) (ofBatch line17_864))) (stitch (ofBatch line17_868) (stitch (ofBatch line17_872) (ofBatch line17_876)))))

#print axioms SunPack.check17_13
end SunPack
