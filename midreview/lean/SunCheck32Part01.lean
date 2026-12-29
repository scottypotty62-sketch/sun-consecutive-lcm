import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_512 : batch plan32 512 4 = true := by decide +kernel
private theorem line32_516 : batch plan32 516 4 = true := by decide +kernel
private theorem line32_520 : batch plan32 520 4 = true := by decide +kernel
private theorem line32_524 : batch plan32 524 4 = true := by decide +kernel
private theorem line32_528 : batch plan32 528 4 = true := by decide +kernel
private theorem line32_532 : batch plan32 532 4 = true := by decide +kernel
private theorem line32_536 : batch plan32 536 4 = true := by decide +kernel
private theorem line32_540 : batch plan32 540 4 = true := by decide +kernel
private theorem line32_544 : batch plan32 544 4 = true := by decide +kernel
private theorem line32_548 : batch plan32 548 4 = true := by decide +kernel
private theorem line32_552 : batch plan32 552 4 = true := by decide +kernel
private theorem line32_556 : batch plan32 556 4 = true := by decide +kernel

theorem check32_1 : RangeOK plan32 512 560 :=
  (stitch (stitch (stitch (ofBatch line32_512) (stitch (ofBatch line32_516) (ofBatch line32_520))) (stitch (ofBatch line32_524) (stitch (ofBatch line32_528) (ofBatch line32_532)))) (stitch (stitch (ofBatch line32_536) (stitch (ofBatch line32_540) (ofBatch line32_544))) (stitch (ofBatch line32_548) (stitch (ofBatch line32_552) (ofBatch line32_556)))))

#print axioms SunPack.check32_1
end SunPack
