import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1800 : batch thin20 1800 4 = true := by decide +kernel
private theorem line20_1804 : batch thin20 1804 4 = true := by decide +kernel
private theorem line20_1808 : batch thin20 1808 4 = true := by decide +kernel
private theorem line20_1812 : batch thin20 1812 4 = true := by decide +kernel
private theorem line20_1816 : batch thin20 1816 4 = true := by decide +kernel
private theorem line20_1820 : batch thin20 1820 4 = true := by decide +kernel
private theorem line20_1824 : batch thin20 1824 4 = true := by decide +kernel
private theorem line20_1828 : batch thin20 1828 4 = true := by decide +kernel
private theorem line20_1832 : batch thin20 1832 4 = true := by decide +kernel
private theorem line20_1836 : batch thin20 1836 4 = true := by decide +kernel

theorem check20_40 : RangeOK thin20 1800 1840 :=
  (stitch (stitch (stitch (ofBatch line20_1800) (ofBatch line20_1804)) (stitch (ofBatch line20_1808) (stitch (ofBatch line20_1812) (ofBatch line20_1816)))) (stitch (stitch (ofBatch line20_1820) (ofBatch line20_1824)) (stitch (ofBatch line20_1828) (stitch (ofBatch line20_1832) (ofBatch line20_1836)))))

#print axioms SunPack.check20_40
end SunPack
