import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1804 : batch plan19 1804 3 = true := by decide +kernel
private theorem line19_1807 : batch plan19 1807 3 = true := by decide +kernel
private theorem line19_1810 : batch plan19 1810 3 = true := by decide +kernel
private theorem line19_1813 : batch plan19 1813 3 = true := by decide +kernel
private theorem line19_1816 : batch plan19 1816 3 = true := by decide +kernel
private theorem line19_1819 : batch plan19 1819 3 = true := by decide +kernel
private theorem line19_1822 : batch plan19 1822 3 = true := by decide +kernel
private theorem line19_1825 : batch plan19 1825 3 = true := by decide +kernel
private theorem line19_1828 : batch plan19 1828 3 = true := by decide +kernel
private theorem line19_1831 : batch plan19 1831 3 = true := by decide +kernel
private theorem line19_1834 : batch plan19 1834 3 = true := by decide +kernel
private theorem line19_1837 : batch plan19 1837 3 = true := by decide +kernel

theorem check19_44 : RangeOK plan19 1804 1840 :=
  (stitch (stitch (stitch (ofBatch line19_1804) (stitch (ofBatch line19_1807) (ofBatch line19_1810))) (stitch (ofBatch line19_1813) (stitch (ofBatch line19_1816) (ofBatch line19_1819)))) (stitch (stitch (ofBatch line19_1822) (stitch (ofBatch line19_1825) (ofBatch line19_1828))) (stitch (ofBatch line19_1831) (stitch (ofBatch line19_1834) (ofBatch line19_1837)))))

#print axioms SunPack.check19_44
end SunPack
