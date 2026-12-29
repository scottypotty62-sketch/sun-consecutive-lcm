import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_832 : batch plan23 832 4 = true := by decide +kernel
private theorem line23_836 : batch plan23 836 4 = true := by decide +kernel
private theorem line23_840 : batch plan23 840 4 = true := by decide +kernel
private theorem line23_844 : batch plan23 844 4 = true := by decide +kernel
private theorem line23_848 : batch plan23 848 4 = true := by decide +kernel
private theorem line23_852 : batch plan23 852 4 = true := by decide +kernel
private theorem line23_856 : batch plan23 856 4 = true := by decide +kernel
private theorem line23_860 : batch plan23 860 4 = true := by decide +kernel
private theorem line23_864 : batch plan23 864 4 = true := by decide +kernel
private theorem line23_868 : batch plan23 868 4 = true := by decide +kernel
private theorem line23_872 : batch plan23 872 4 = true := by decide +kernel
private theorem line23_876 : batch plan23 876 4 = true := by decide +kernel

theorem check23_13 : RangeOK plan23 832 880 :=
  (stitch (stitch (stitch (ofBatch line23_832) (stitch (ofBatch line23_836) (ofBatch line23_840))) (stitch (ofBatch line23_844) (stitch (ofBatch line23_848) (ofBatch line23_852)))) (stitch (stitch (ofBatch line23_856) (stitch (ofBatch line23_860) (ofBatch line23_864))) (stitch (ofBatch line23_868) (stitch (ofBatch line23_872) (ofBatch line23_876)))))

#print axioms SunPack.check23_13
end SunPack
