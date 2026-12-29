import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2624 : batch plan32 2624 4 = true := by decide +kernel
private theorem line32_2628 : batch plan32 2628 4 = true := by decide +kernel
private theorem line32_2632 : batch plan32 2632 4 = true := by decide +kernel
private theorem line32_2636 : batch plan32 2636 4 = true := by decide +kernel
private theorem line32_2640 : batch plan32 2640 4 = true := by decide +kernel
private theorem line32_2644 : batch plan32 2644 4 = true := by decide +kernel
private theorem line32_2648 : batch plan32 2648 4 = true := by decide +kernel
private theorem line32_2652 : batch plan32 2652 4 = true := by decide +kernel
private theorem line32_2656 : batch plan32 2656 4 = true := by decide +kernel
private theorem line32_2660 : batch plan32 2660 4 = true := by decide +kernel
private theorem line32_2664 : batch plan32 2664 4 = true := by decide +kernel
private theorem line32_2668 : batch plan32 2668 4 = true := by decide +kernel

theorem check32_45 : RangeOK plan32 2624 2672 :=
  (stitch (stitch (stitch (ofBatch line32_2624) (stitch (ofBatch line32_2628) (ofBatch line32_2632))) (stitch (ofBatch line32_2636) (stitch (ofBatch line32_2640) (ofBatch line32_2644)))) (stitch (stitch (ofBatch line32_2648) (stitch (ofBatch line32_2652) (ofBatch line32_2656))) (stitch (ofBatch line32_2660) (stitch (ofBatch line32_2664) (ofBatch line32_2668)))))

#print axioms SunPack.check32_45
end SunPack
