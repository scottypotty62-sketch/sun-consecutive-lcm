import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2640 : batch thin20 2640 4 = true := by decide +kernel
private theorem line20_2644 : batch thin20 2644 4 = true := by decide +kernel
private theorem line20_2648 : batch thin20 2648 4 = true := by decide +kernel
private theorem line20_2652 : batch thin20 2652 4 = true := by decide +kernel
private theorem line20_2656 : batch thin20 2656 4 = true := by decide +kernel
private theorem line20_2660 : batch thin20 2660 4 = true := by decide +kernel
private theorem line20_2664 : batch thin20 2664 4 = true := by decide +kernel
private theorem line20_2668 : batch thin20 2668 4 = true := by decide +kernel
private theorem line20_2672 : batch thin20 2672 4 = true := by decide +kernel
private theorem line20_2676 : batch thin20 2676 4 = true := by decide +kernel

theorem check20_61 : RangeOK thin20 2640 2680 :=
  (stitch (stitch (stitch (ofBatch line20_2640) (ofBatch line20_2644)) (stitch (ofBatch line20_2648) (stitch (ofBatch line20_2652) (ofBatch line20_2656)))) (stitch (stitch (ofBatch line20_2660) (ofBatch line20_2664)) (stitch (ofBatch line20_2668) (stitch (ofBatch line20_2672) (ofBatch line20_2676)))))

#print axioms SunPack.check20_61
end SunPack
