import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3880 : batch thin20 3880 4 = true := by decide +kernel
private theorem line20_3884 : batch thin20 3884 4 = true := by decide +kernel
private theorem line20_3888 : batch thin20 3888 4 = true := by decide +kernel
private theorem line20_3892 : batch thin20 3892 4 = true := by decide +kernel
private theorem line20_3896 : batch thin20 3896 4 = true := by decide +kernel
private theorem line20_3900 : batch thin20 3900 4 = true := by decide +kernel
private theorem line20_3904 : batch thin20 3904 4 = true := by decide +kernel
private theorem line20_3908 : batch thin20 3908 4 = true := by decide +kernel
private theorem line20_3912 : batch thin20 3912 4 = true := by decide +kernel
private theorem line20_3916 : batch thin20 3916 4 = true := by decide +kernel

theorem check20_92 : RangeOK thin20 3880 3920 :=
  (stitch (stitch (stitch (ofBatch line20_3880) (ofBatch line20_3884)) (stitch (ofBatch line20_3888) (stitch (ofBatch line20_3892) (ofBatch line20_3896)))) (stitch (stitch (ofBatch line20_3900) (ofBatch line20_3904)) (stitch (ofBatch line20_3908) (stitch (ofBatch line20_3912) (ofBatch line20_3916)))))

#print axioms SunPack.check20_92
end SunPack
