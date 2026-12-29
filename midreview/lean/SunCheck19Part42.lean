import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1732 : batch plan19 1732 3 = true := by decide +kernel
private theorem line19_1735 : batch plan19 1735 3 = true := by decide +kernel
private theorem line19_1738 : batch plan19 1738 3 = true := by decide +kernel
private theorem line19_1741 : batch plan19 1741 3 = true := by decide +kernel
private theorem line19_1744 : batch plan19 1744 3 = true := by decide +kernel
private theorem line19_1747 : batch plan19 1747 3 = true := by decide +kernel
private theorem line19_1750 : batch plan19 1750 3 = true := by decide +kernel
private theorem line19_1753 : batch plan19 1753 3 = true := by decide +kernel
private theorem line19_1756 : batch plan19 1756 3 = true := by decide +kernel
private theorem line19_1759 : batch plan19 1759 3 = true := by decide +kernel
private theorem line19_1762 : batch plan19 1762 3 = true := by decide +kernel
private theorem line19_1765 : batch plan19 1765 3 = true := by decide +kernel

theorem check19_42 : RangeOK plan19 1732 1768 :=
  (stitch (stitch (stitch (ofBatch line19_1732) (stitch (ofBatch line19_1735) (ofBatch line19_1738))) (stitch (ofBatch line19_1741) (stitch (ofBatch line19_1744) (ofBatch line19_1747)))) (stitch (stitch (ofBatch line19_1750) (stitch (ofBatch line19_1753) (ofBatch line19_1756))) (stitch (ofBatch line19_1759) (stitch (ofBatch line19_1762) (ofBatch line19_1765)))))

#print axioms SunPack.check19_42
end SunPack
