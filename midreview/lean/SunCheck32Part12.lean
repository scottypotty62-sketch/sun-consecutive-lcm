import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1040 : batch plan32 1040 4 = true := by decide +kernel
private theorem line32_1044 : batch plan32 1044 4 = true := by decide +kernel
private theorem line32_1048 : batch plan32 1048 4 = true := by decide +kernel
private theorem line32_1052 : batch plan32 1052 4 = true := by decide +kernel
private theorem line32_1056 : batch plan32 1056 4 = true := by decide +kernel
private theorem line32_1060 : batch plan32 1060 4 = true := by decide +kernel
private theorem line32_1064 : batch plan32 1064 4 = true := by decide +kernel
private theorem line32_1068 : batch plan32 1068 4 = true := by decide +kernel
private theorem line32_1072 : batch plan32 1072 4 = true := by decide +kernel
private theorem line32_1076 : batch plan32 1076 4 = true := by decide +kernel
private theorem line32_1080 : batch plan32 1080 4 = true := by decide +kernel
private theorem line32_1084 : batch plan32 1084 4 = true := by decide +kernel

theorem check32_12 : RangeOK plan32 1040 1088 :=
  (stitch (stitch (stitch (ofBatch line32_1040) (stitch (ofBatch line32_1044) (ofBatch line32_1048))) (stitch (ofBatch line32_1052) (stitch (ofBatch line32_1056) (ofBatch line32_1060)))) (stitch (stitch (ofBatch line32_1064) (stitch (ofBatch line32_1068) (ofBatch line32_1072))) (stitch (ofBatch line32_1076) (stitch (ofBatch line32_1080) (ofBatch line32_1084)))))

#print axioms SunPack.check32_12
end SunPack
