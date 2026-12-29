import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1120 : batch plan19 1120 3 = true := by decide +kernel
private theorem line19_1123 : batch plan19 1123 3 = true := by decide +kernel
private theorem line19_1126 : batch plan19 1126 3 = true := by decide +kernel
private theorem line19_1129 : batch plan19 1129 3 = true := by decide +kernel
private theorem line19_1132 : batch plan19 1132 3 = true := by decide +kernel
private theorem line19_1135 : batch plan19 1135 3 = true := by decide +kernel
private theorem line19_1138 : batch plan19 1138 3 = true := by decide +kernel
private theorem line19_1141 : batch plan19 1141 3 = true := by decide +kernel
private theorem line19_1144 : batch plan19 1144 3 = true := by decide +kernel
private theorem line19_1147 : batch plan19 1147 3 = true := by decide +kernel
private theorem line19_1150 : batch plan19 1150 3 = true := by decide +kernel
private theorem line19_1153 : batch plan19 1153 3 = true := by decide +kernel

theorem check19_25 : RangeOK plan19 1120 1156 :=
  (stitch (stitch (stitch (ofBatch line19_1120) (stitch (ofBatch line19_1123) (ofBatch line19_1126))) (stitch (ofBatch line19_1129) (stitch (ofBatch line19_1132) (ofBatch line19_1135)))) (stitch (stitch (ofBatch line19_1138) (stitch (ofBatch line19_1141) (ofBatch line19_1144))) (stitch (ofBatch line19_1147) (stitch (ofBatch line19_1150) (ofBatch line19_1153)))))

#print axioms SunPack.check19_25
end SunPack
