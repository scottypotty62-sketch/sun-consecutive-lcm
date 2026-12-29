import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1768 : batch plan19 1768 3 = true := by decide +kernel
private theorem line19_1771 : batch plan19 1771 3 = true := by decide +kernel
private theorem line19_1774 : batch plan19 1774 3 = true := by decide +kernel
private theorem line19_1777 : batch plan19 1777 3 = true := by decide +kernel
private theorem line19_1780 : batch plan19 1780 3 = true := by decide +kernel
private theorem line19_1783 : batch plan19 1783 3 = true := by decide +kernel
private theorem line19_1786 : batch plan19 1786 3 = true := by decide +kernel
private theorem line19_1789 : batch plan19 1789 3 = true := by decide +kernel
private theorem line19_1792 : batch plan19 1792 3 = true := by decide +kernel
private theorem line19_1795 : batch plan19 1795 3 = true := by decide +kernel
private theorem line19_1798 : batch plan19 1798 3 = true := by decide +kernel
private theorem line19_1801 : batch plan19 1801 3 = true := by decide +kernel

theorem check19_43 : RangeOK plan19 1768 1804 :=
  (stitch (stitch (stitch (ofBatch line19_1768) (stitch (ofBatch line19_1771) (ofBatch line19_1774))) (stitch (ofBatch line19_1777) (stitch (ofBatch line19_1780) (ofBatch line19_1783)))) (stitch (stitch (ofBatch line19_1786) (stitch (ofBatch line19_1789) (ofBatch line19_1792))) (stitch (ofBatch line19_1795) (stitch (ofBatch line19_1798) (ofBatch line19_1801)))))

#print axioms SunPack.check19_43
end SunPack
