import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2576 : batch plan32 2576 4 = true := by decide +kernel
private theorem line32_2580 : batch plan32 2580 4 = true := by decide +kernel
private theorem line32_2584 : batch plan32 2584 4 = true := by decide +kernel
private theorem line32_2588 : batch plan32 2588 4 = true := by decide +kernel
private theorem line32_2592 : batch plan32 2592 4 = true := by decide +kernel
private theorem line32_2596 : batch plan32 2596 4 = true := by decide +kernel
private theorem line32_2600 : batch plan32 2600 4 = true := by decide +kernel
private theorem line32_2604 : batch plan32 2604 4 = true := by decide +kernel
private theorem line32_2608 : batch plan32 2608 4 = true := by decide +kernel
private theorem line32_2612 : batch plan32 2612 4 = true := by decide +kernel
private theorem line32_2616 : batch plan32 2616 4 = true := by decide +kernel
private theorem line32_2620 : batch plan32 2620 4 = true := by decide +kernel

theorem check32_44 : RangeOK plan32 2576 2624 :=
  (stitch (stitch (stitch (ofBatch line32_2576) (stitch (ofBatch line32_2580) (ofBatch line32_2584))) (stitch (ofBatch line32_2588) (stitch (ofBatch line32_2592) (ofBatch line32_2596)))) (stitch (stitch (ofBatch line32_2600) (stitch (ofBatch line32_2604) (ofBatch line32_2608))) (stitch (ofBatch line32_2612) (stitch (ofBatch line32_2616) (ofBatch line32_2620)))))

#print axioms SunPack.check32_44
end SunPack
