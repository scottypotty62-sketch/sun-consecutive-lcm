import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1024 : batch plan23 1024 4 = true := by decide +kernel
private theorem line23_1028 : batch plan23 1028 4 = true := by decide +kernel
private theorem line23_1032 : batch plan23 1032 4 = true := by decide +kernel
private theorem line23_1036 : batch plan23 1036 4 = true := by decide +kernel
private theorem line23_1040 : batch plan23 1040 4 = true := by decide +kernel
private theorem line23_1044 : batch plan23 1044 4 = true := by decide +kernel
private theorem line23_1048 : batch plan23 1048 4 = true := by decide +kernel
private theorem line23_1052 : batch plan23 1052 4 = true := by decide +kernel
private theorem line23_1056 : batch plan23 1056 4 = true := by decide +kernel
private theorem line23_1060 : batch plan23 1060 4 = true := by decide +kernel
private theorem line23_1064 : batch plan23 1064 4 = true := by decide +kernel
private theorem line23_1068 : batch plan23 1068 4 = true := by decide +kernel

theorem check23_17 : RangeOK plan23 1024 1072 :=
  (stitch (stitch (stitch (ofBatch line23_1024) (stitch (ofBatch line23_1028) (ofBatch line23_1032))) (stitch (ofBatch line23_1036) (stitch (ofBatch line23_1040) (ofBatch line23_1044)))) (stitch (stitch (ofBatch line23_1048) (stitch (ofBatch line23_1052) (ofBatch line23_1056))) (stitch (ofBatch line23_1060) (stitch (ofBatch line23_1064) (ofBatch line23_1068)))))

#print axioms SunPack.check23_17
end SunPack
