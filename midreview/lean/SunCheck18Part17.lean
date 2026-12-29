import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1024 : batch plan18 1024 4 = true := by decide +kernel
private theorem line18_1028 : batch plan18 1028 4 = true := by decide +kernel
private theorem line18_1032 : batch plan18 1032 4 = true := by decide +kernel
private theorem line18_1036 : batch plan18 1036 4 = true := by decide +kernel
private theorem line18_1040 : batch plan18 1040 4 = true := by decide +kernel
private theorem line18_1044 : batch plan18 1044 4 = true := by decide +kernel
private theorem line18_1048 : batch plan18 1048 4 = true := by decide +kernel
private theorem line18_1052 : batch plan18 1052 4 = true := by decide +kernel
private theorem line18_1056 : batch plan18 1056 4 = true := by decide +kernel
private theorem line18_1060 : batch plan18 1060 4 = true := by decide +kernel
private theorem line18_1064 : batch plan18 1064 4 = true := by decide +kernel
private theorem line18_1068 : batch plan18 1068 4 = true := by decide +kernel

theorem check18_17 : RangeOK plan18 1024 1072 :=
  (stitch (stitch (stitch (ofBatch line18_1024) (stitch (ofBatch line18_1028) (ofBatch line18_1032))) (stitch (ofBatch line18_1036) (stitch (ofBatch line18_1040) (ofBatch line18_1044)))) (stitch (stitch (ofBatch line18_1048) (stitch (ofBatch line18_1052) (ofBatch line18_1056))) (stitch (ofBatch line18_1060) (stitch (ofBatch line18_1064) (ofBatch line18_1068)))))

#print axioms SunPack.check18_17
end SunPack
