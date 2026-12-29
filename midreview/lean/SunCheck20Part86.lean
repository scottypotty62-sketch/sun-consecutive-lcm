import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3640 : batch thin20 3640 4 = true := by decide +kernel
private theorem line20_3644 : batch thin20 3644 4 = true := by decide +kernel
private theorem line20_3648 : batch thin20 3648 4 = true := by decide +kernel
private theorem line20_3652 : batch thin20 3652 4 = true := by decide +kernel
private theorem line20_3656 : batch thin20 3656 4 = true := by decide +kernel
private theorem line20_3660 : batch thin20 3660 4 = true := by decide +kernel
private theorem line20_3664 : batch thin20 3664 4 = true := by decide +kernel
private theorem line20_3668 : batch thin20 3668 4 = true := by decide +kernel
private theorem line20_3672 : batch thin20 3672 4 = true := by decide +kernel
private theorem line20_3676 : batch thin20 3676 4 = true := by decide +kernel

theorem check20_86 : RangeOK thin20 3640 3680 :=
  (stitch (stitch (stitch (ofBatch line20_3640) (ofBatch line20_3644)) (stitch (ofBatch line20_3648) (stitch (ofBatch line20_3652) (ofBatch line20_3656)))) (stitch (stitch (ofBatch line20_3660) (ofBatch line20_3664)) (stitch (ofBatch line20_3668) (stitch (ofBatch line20_3672) (ofBatch line20_3676)))))

#print axioms SunPack.check20_86
end SunPack
