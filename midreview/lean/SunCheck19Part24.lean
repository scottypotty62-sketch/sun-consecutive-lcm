import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1084 : batch plan19 1084 3 = true := by decide +kernel
private theorem line19_1087 : batch plan19 1087 3 = true := by decide +kernel
private theorem line19_1090 : batch plan19 1090 3 = true := by decide +kernel
private theorem line19_1093 : batch plan19 1093 3 = true := by decide +kernel
private theorem line19_1096 : batch plan19 1096 3 = true := by decide +kernel
private theorem line19_1099 : batch plan19 1099 3 = true := by decide +kernel
private theorem line19_1102 : batch plan19 1102 3 = true := by decide +kernel
private theorem line19_1105 : batch plan19 1105 3 = true := by decide +kernel
private theorem line19_1108 : batch plan19 1108 3 = true := by decide +kernel
private theorem line19_1111 : batch plan19 1111 3 = true := by decide +kernel
private theorem line19_1114 : batch plan19 1114 3 = true := by decide +kernel
private theorem line19_1117 : batch plan19 1117 3 = true := by decide +kernel

theorem check19_24 : RangeOK plan19 1084 1120 :=
  (stitch (stitch (stitch (ofBatch line19_1084) (stitch (ofBatch line19_1087) (ofBatch line19_1090))) (stitch (ofBatch line19_1093) (stitch (ofBatch line19_1096) (ofBatch line19_1099)))) (stitch (stitch (ofBatch line19_1102) (stitch (ofBatch line19_1105) (ofBatch line19_1108))) (stitch (ofBatch line19_1111) (stitch (ofBatch line19_1114) (ofBatch line19_1117)))))

#print axioms SunPack.check19_24
end SunPack
