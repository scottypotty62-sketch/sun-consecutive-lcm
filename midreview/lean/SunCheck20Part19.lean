import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_960 : batch plan20 960 4 = true := by decide +kernel
private theorem line20_964 : batch plan20 964 4 = true := by decide +kernel
private theorem line20_968 : batch plan20 968 4 = true := by decide +kernel
private theorem line20_972 : batch plan20 972 4 = true := by decide +kernel
private theorem line20_976 : batch plan20 976 4 = true := by decide +kernel
private theorem line20_980 : batch plan20 980 4 = true := by decide +kernel
private theorem line20_984 : batch plan20 984 4 = true := by decide +kernel
private theorem line20_988 : batch plan20 988 4 = true := by decide +kernel
private theorem line20_992 : batch plan20 992 4 = true := by decide +kernel
private theorem line20_996 : batch plan20 996 4 = true := by decide +kernel

theorem check20_19 : RangeOK plan20 960 1000 :=
  (stitch (stitch (stitch (ofBatch line20_960) (ofBatch line20_964)) (stitch (ofBatch line20_968) (stitch (ofBatch line20_972) (ofBatch line20_976)))) (stitch (stitch (ofBatch line20_980) (ofBatch line20_984)) (stitch (ofBatch line20_988) (stitch (ofBatch line20_992) (ofBatch line20_996)))))

#print axioms SunPack.check20_19
end SunPack
