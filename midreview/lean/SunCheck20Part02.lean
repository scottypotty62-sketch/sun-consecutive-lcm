import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_280 : batch plan20 280 4 = true := by decide +kernel
private theorem line20_284 : batch plan20 284 4 = true := by decide +kernel
private theorem line20_288 : batch plan20 288 4 = true := by decide +kernel
private theorem line20_292 : batch plan20 292 4 = true := by decide +kernel
private theorem line20_296 : batch plan20 296 4 = true := by decide +kernel
private theorem line20_300 : batch plan20 300 4 = true := by decide +kernel
private theorem line20_304 : batch plan20 304 4 = true := by decide +kernel
private theorem line20_308 : batch plan20 308 4 = true := by decide +kernel
private theorem line20_312 : batch plan20 312 4 = true := by decide +kernel
private theorem line20_316 : batch plan20 316 4 = true := by decide +kernel

theorem check20_2 : RangeOK plan20 280 320 :=
  (stitch (stitch (stitch (ofBatch line20_280) (ofBatch line20_284)) (stitch (ofBatch line20_288) (stitch (ofBatch line20_292) (ofBatch line20_296)))) (stitch (stitch (ofBatch line20_300) (ofBatch line20_304)) (stitch (ofBatch line20_308) (stitch (ofBatch line20_312) (ofBatch line20_316)))))

#print axioms SunPack.check20_2
end SunPack
