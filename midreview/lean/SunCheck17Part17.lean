import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1024 : batch plan17 1024 4 = true := by decide +kernel
private theorem line17_1028 : batch plan17 1028 4 = true := by decide +kernel
private theorem line17_1032 : batch plan17 1032 4 = true := by decide +kernel
private theorem line17_1036 : batch plan17 1036 4 = true := by decide +kernel
private theorem line17_1040 : batch plan17 1040 4 = true := by decide +kernel
private theorem line17_1044 : batch plan17 1044 4 = true := by decide +kernel
private theorem line17_1048 : batch plan17 1048 4 = true := by decide +kernel
private theorem line17_1052 : batch plan17 1052 4 = true := by decide +kernel
private theorem line17_1056 : batch plan17 1056 4 = true := by decide +kernel
private theorem line17_1060 : batch plan17 1060 4 = true := by decide +kernel
private theorem line17_1064 : batch plan17 1064 4 = true := by decide +kernel
private theorem line17_1068 : batch plan17 1068 4 = true := by decide +kernel

theorem check17_17 : RangeOK plan17 1024 1072 :=
  (stitch (stitch (stitch (ofBatch line17_1024) (stitch (ofBatch line17_1028) (ofBatch line17_1032))) (stitch (ofBatch line17_1036) (stitch (ofBatch line17_1040) (ofBatch line17_1044)))) (stitch (stitch (ofBatch line17_1048) (stitch (ofBatch line17_1052) (ofBatch line17_1056))) (stitch (ofBatch line17_1060) (stitch (ofBatch line17_1064) (ofBatch line17_1068)))))

#print axioms SunPack.check17_17
end SunPack
