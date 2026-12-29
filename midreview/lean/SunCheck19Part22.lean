import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1012 : batch plan19 1012 3 = true := by decide +kernel
private theorem line19_1015 : batch plan19 1015 3 = true := by decide +kernel
private theorem line19_1018 : batch plan19 1018 3 = true := by decide +kernel
private theorem line19_1021 : batch plan19 1021 3 = true := by decide +kernel
private theorem line19_1024 : batch plan19 1024 3 = true := by decide +kernel
private theorem line19_1027 : batch plan19 1027 3 = true := by decide +kernel
private theorem line19_1030 : batch plan19 1030 3 = true := by decide +kernel
private theorem line19_1033 : batch plan19 1033 3 = true := by decide +kernel
private theorem line19_1036 : batch plan19 1036 3 = true := by decide +kernel
private theorem line19_1039 : batch plan19 1039 3 = true := by decide +kernel
private theorem line19_1042 : batch plan19 1042 3 = true := by decide +kernel
private theorem line19_1045 : batch plan19 1045 3 = true := by decide +kernel

theorem check19_22 : RangeOK plan19 1012 1048 :=
  (stitch (stitch (stitch (ofBatch line19_1012) (stitch (ofBatch line19_1015) (ofBatch line19_1018))) (stitch (ofBatch line19_1021) (stitch (ofBatch line19_1024) (ofBatch line19_1027)))) (stitch (stitch (ofBatch line19_1030) (stitch (ofBatch line19_1033) (ofBatch line19_1036))) (stitch (ofBatch line19_1039) (stitch (ofBatch line19_1042) (ofBatch line19_1045)))))

#print axioms SunPack.check19_22
end SunPack
