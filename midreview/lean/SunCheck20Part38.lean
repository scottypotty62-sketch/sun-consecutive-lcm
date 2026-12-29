import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1720 : batch thin20 1720 4 = true := by decide +kernel
private theorem line20_1724 : batch thin20 1724 4 = true := by decide +kernel
private theorem line20_1728 : batch thin20 1728 4 = true := by decide +kernel
private theorem line20_1732 : batch thin20 1732 4 = true := by decide +kernel
private theorem line20_1736 : batch thin20 1736 4 = true := by decide +kernel
private theorem line20_1740 : batch thin20 1740 4 = true := by decide +kernel
private theorem line20_1744 : batch thin20 1744 4 = true := by decide +kernel
private theorem line20_1748 : batch thin20 1748 4 = true := by decide +kernel
private theorem line20_1752 : batch thin20 1752 4 = true := by decide +kernel
private theorem line20_1756 : batch thin20 1756 4 = true := by decide +kernel

theorem check20_38 : RangeOK thin20 1720 1760 :=
  (stitch (stitch (stitch (ofBatch line20_1720) (ofBatch line20_1724)) (stitch (ofBatch line20_1728) (stitch (ofBatch line20_1732) (ofBatch line20_1736)))) (stitch (stitch (ofBatch line20_1740) (ofBatch line20_1744)) (stitch (ofBatch line20_1748) (stitch (ofBatch line20_1752) (ofBatch line20_1756)))))

#print axioms SunPack.check20_38
end SunPack
