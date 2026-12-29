import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1040 : batch plan20 1040 4 = true := by decide +kernel
private theorem line20_1044 : batch plan20 1044 4 = true := by decide +kernel
private theorem line20_1048 : batch plan20 1048 4 = true := by decide +kernel
private theorem line20_1052 : batch plan20 1052 4 = true := by decide +kernel
private theorem line20_1056 : batch plan20 1056 4 = true := by decide +kernel
private theorem line20_1060 : batch plan20 1060 4 = true := by decide +kernel
private theorem line20_1064 : batch plan20 1064 4 = true := by decide +kernel
private theorem line20_1068 : batch plan20 1068 4 = true := by decide +kernel
private theorem line20_1072 : batch plan20 1072 4 = true := by decide +kernel
private theorem line20_1076 : batch plan20 1076 4 = true := by decide +kernel

theorem check20_21 : RangeOK plan20 1040 1080 :=
  (stitch (stitch (stitch (ofBatch line20_1040) (ofBatch line20_1044)) (stitch (ofBatch line20_1048) (stitch (ofBatch line20_1052) (ofBatch line20_1056)))) (stitch (stitch (ofBatch line20_1060) (ofBatch line20_1064)) (stitch (ofBatch line20_1068) (stitch (ofBatch line20_1072) (ofBatch line20_1076)))))

#print axioms SunPack.check20_21
end SunPack
