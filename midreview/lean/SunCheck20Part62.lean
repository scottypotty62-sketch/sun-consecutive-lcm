import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2680 : batch thin20 2680 4 = true := by decide +kernel
private theorem line20_2684 : batch thin20 2684 4 = true := by decide +kernel
private theorem line20_2688 : batch thin20 2688 4 = true := by decide +kernel
private theorem line20_2692 : batch thin20 2692 4 = true := by decide +kernel
private theorem line20_2696 : batch thin20 2696 4 = true := by decide +kernel
private theorem line20_2700 : batch thin20 2700 4 = true := by decide +kernel
private theorem line20_2704 : batch thin20 2704 4 = true := by decide +kernel
private theorem line20_2708 : batch thin20 2708 4 = true := by decide +kernel
private theorem line20_2712 : batch thin20 2712 4 = true := by decide +kernel
private theorem line20_2716 : batch thin20 2716 4 = true := by decide +kernel

theorem check20_62 : RangeOK thin20 2680 2720 :=
  (stitch (stitch (stitch (ofBatch line20_2680) (ofBatch line20_2684)) (stitch (ofBatch line20_2688) (stitch (ofBatch line20_2692) (ofBatch line20_2696)))) (stitch (stitch (ofBatch line20_2700) (ofBatch line20_2704)) (stitch (ofBatch line20_2708) (stitch (ofBatch line20_2712) (ofBatch line20_2716)))))

#print axioms SunPack.check20_62
end SunPack
