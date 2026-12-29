import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1156 : batch plan19 1156 3 = true := by decide +kernel
private theorem line19_1159 : batch plan19 1159 3 = true := by decide +kernel
private theorem line19_1162 : batch plan19 1162 3 = true := by decide +kernel
private theorem line19_1165 : batch plan19 1165 3 = true := by decide +kernel
private theorem line19_1168 : batch plan19 1168 3 = true := by decide +kernel
private theorem line19_1171 : batch plan19 1171 3 = true := by decide +kernel
private theorem line19_1174 : batch plan19 1174 3 = true := by decide +kernel
private theorem line19_1177 : batch plan19 1177 3 = true := by decide +kernel
private theorem line19_1180 : batch plan19 1180 3 = true := by decide +kernel
private theorem line19_1183 : batch plan19 1183 3 = true := by decide +kernel
private theorem line19_1186 : batch plan19 1186 3 = true := by decide +kernel
private theorem line19_1189 : batch plan19 1189 3 = true := by decide +kernel

theorem check19_26 : RangeOK plan19 1156 1192 :=
  (stitch (stitch (stitch (ofBatch line19_1156) (stitch (ofBatch line19_1159) (ofBatch line19_1162))) (stitch (ofBatch line19_1165) (stitch (ofBatch line19_1168) (ofBatch line19_1171)))) (stitch (stitch (ofBatch line19_1174) (stitch (ofBatch line19_1177) (ofBatch line19_1180))) (stitch (ofBatch line19_1183) (stitch (ofBatch line19_1186) (ofBatch line19_1189)))))

#print axioms SunPack.check19_26
end SunPack
