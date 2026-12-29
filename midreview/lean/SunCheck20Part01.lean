import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_240 : batch plan20 240 4 = true := by decide +kernel
private theorem line20_244 : batch plan20 244 4 = true := by decide +kernel
private theorem line20_248 : batch plan20 248 4 = true := by decide +kernel
private theorem line20_252 : batch plan20 252 4 = true := by decide +kernel
private theorem line20_256 : batch plan20 256 4 = true := by decide +kernel
private theorem line20_260 : batch plan20 260 4 = true := by decide +kernel
private theorem line20_264 : batch plan20 264 4 = true := by decide +kernel
private theorem line20_268 : batch plan20 268 4 = true := by decide +kernel
private theorem line20_272 : batch plan20 272 4 = true := by decide +kernel
private theorem line20_276 : batch plan20 276 4 = true := by decide +kernel

theorem check20_1 : RangeOK plan20 240 280 :=
  (stitch (stitch (stitch (ofBatch line20_240) (ofBatch line20_244)) (stitch (ofBatch line20_248) (stitch (ofBatch line20_252) (ofBatch line20_256)))) (stitch (stitch (ofBatch line20_260) (ofBatch line20_264)) (stitch (ofBatch line20_268) (stitch (ofBatch line20_272) (ofBatch line20_276)))))

#print axioms SunPack.check20_1
end SunPack
