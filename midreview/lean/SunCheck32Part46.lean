import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2672 : batch plan32 2672 4 = true := by decide +kernel
private theorem line32_2676 : batch plan32 2676 4 = true := by decide +kernel
private theorem line32_2680 : batch plan32 2680 4 = true := by decide +kernel
private theorem line32_2684 : batch plan32 2684 4 = true := by decide +kernel
private theorem line32_2688 : batch plan32 2688 4 = true := by decide +kernel
private theorem line32_2692 : batch plan32 2692 4 = true := by decide +kernel
private theorem line32_2696 : batch plan32 2696 4 = true := by decide +kernel
private theorem line32_2700 : batch plan32 2700 4 = true := by decide +kernel
private theorem line32_2704 : batch plan32 2704 4 = true := by decide +kernel
private theorem line32_2708 : batch plan32 2708 4 = true := by decide +kernel
private theorem line32_2712 : batch plan32 2712 4 = true := by decide +kernel
private theorem line32_2716 : batch plan32 2716 4 = true := by decide +kernel

theorem check32_46 : RangeOK plan32 2672 2720 :=
  (stitch (stitch (stitch (ofBatch line32_2672) (stitch (ofBatch line32_2676) (ofBatch line32_2680))) (stitch (ofBatch line32_2684) (stitch (ofBatch line32_2688) (ofBatch line32_2692)))) (stitch (stitch (ofBatch line32_2696) (stitch (ofBatch line32_2700) (ofBatch line32_2704))) (stitch (ofBatch line32_2708) (stitch (ofBatch line32_2712) (ofBatch line32_2716)))))

#print axioms SunPack.check32_46
end SunPack
