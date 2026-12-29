import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1048 : batch plan19 1048 3 = true := by decide +kernel
private theorem line19_1051 : batch plan19 1051 3 = true := by decide +kernel
private theorem line19_1054 : batch plan19 1054 3 = true := by decide +kernel
private theorem line19_1057 : batch plan19 1057 3 = true := by decide +kernel
private theorem line19_1060 : batch plan19 1060 3 = true := by decide +kernel
private theorem line19_1063 : batch plan19 1063 3 = true := by decide +kernel
private theorem line19_1066 : batch plan19 1066 3 = true := by decide +kernel
private theorem line19_1069 : batch plan19 1069 3 = true := by decide +kernel
private theorem line19_1072 : batch plan19 1072 3 = true := by decide +kernel
private theorem line19_1075 : batch plan19 1075 3 = true := by decide +kernel
private theorem line19_1078 : batch plan19 1078 3 = true := by decide +kernel
private theorem line19_1081 : batch plan19 1081 3 = true := by decide +kernel

theorem check19_23 : RangeOK plan19 1048 1084 :=
  (stitch (stitch (stitch (ofBatch line19_1048) (stitch (ofBatch line19_1051) (ofBatch line19_1054))) (stitch (ofBatch line19_1057) (stitch (ofBatch line19_1060) (ofBatch line19_1063)))) (stitch (stitch (ofBatch line19_1066) (stitch (ofBatch line19_1069) (ofBatch line19_1072))) (stitch (ofBatch line19_1075) (stitch (ofBatch line19_1078) (ofBatch line19_1081)))))

#print axioms SunPack.check19_23
end SunPack
