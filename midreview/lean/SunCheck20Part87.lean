import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3680 : batch thin20 3680 4 = true := by decide +kernel
private theorem line20_3684 : batch thin20 3684 4 = true := by decide +kernel
private theorem line20_3688 : batch thin20 3688 4 = true := by decide +kernel
private theorem line20_3692 : batch thin20 3692 4 = true := by decide +kernel
private theorem line20_3696 : batch thin20 3696 4 = true := by decide +kernel
private theorem line20_3700 : batch thin20 3700 4 = true := by decide +kernel
private theorem line20_3704 : batch thin20 3704 4 = true := by decide +kernel
private theorem line20_3708 : batch thin20 3708 4 = true := by decide +kernel
private theorem line20_3712 : batch thin20 3712 4 = true := by decide +kernel
private theorem line20_3716 : batch thin20 3716 4 = true := by decide +kernel

theorem check20_87 : RangeOK thin20 3680 3720 :=
  (stitch (stitch (stitch (ofBatch line20_3680) (ofBatch line20_3684)) (stitch (ofBatch line20_3688) (stitch (ofBatch line20_3692) (ofBatch line20_3696)))) (stitch (stitch (ofBatch line20_3700) (ofBatch line20_3704)) (stitch (ofBatch line20_3708) (stitch (ofBatch line20_3712) (ofBatch line20_3716)))))

#print axioms SunPack.check20_87
end SunPack
