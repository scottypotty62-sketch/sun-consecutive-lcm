import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1680 : batch thin20 1680 4 = true := by decide +kernel
private theorem line20_1684 : batch thin20 1684 4 = true := by decide +kernel
private theorem line20_1688 : batch thin20 1688 4 = true := by decide +kernel
private theorem line20_1692 : batch thin20 1692 4 = true := by decide +kernel
private theorem line20_1696 : batch thin20 1696 4 = true := by decide +kernel
private theorem line20_1700 : batch thin20 1700 4 = true := by decide +kernel
private theorem line20_1704 : batch thin20 1704 4 = true := by decide +kernel
private theorem line20_1708 : batch thin20 1708 4 = true := by decide +kernel
private theorem line20_1712 : batch thin20 1712 4 = true := by decide +kernel
private theorem line20_1716 : batch thin20 1716 4 = true := by decide +kernel

theorem check20_37 : RangeOK thin20 1680 1720 :=
  (stitch (stitch (stitch (ofBatch line20_1680) (ofBatch line20_1684)) (stitch (ofBatch line20_1688) (stitch (ofBatch line20_1692) (ofBatch line20_1696)))) (stitch (stitch (ofBatch line20_1700) (ofBatch line20_1704)) (stitch (ofBatch line20_1708) (stitch (ofBatch line20_1712) (ofBatch line20_1716)))))

#print axioms SunPack.check20_37
end SunPack
