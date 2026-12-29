import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1660 : batch plan19 1660 3 = true := by decide +kernel
private theorem line19_1663 : batch plan19 1663 3 = true := by decide +kernel
private theorem line19_1666 : batch plan19 1666 3 = true := by decide +kernel
private theorem line19_1669 : batch plan19 1669 3 = true := by decide +kernel
private theorem line19_1672 : batch plan19 1672 3 = true := by decide +kernel
private theorem line19_1675 : batch plan19 1675 3 = true := by decide +kernel
private theorem line19_1678 : batch plan19 1678 3 = true := by decide +kernel
private theorem line19_1681 : batch plan19 1681 3 = true := by decide +kernel
private theorem line19_1684 : batch plan19 1684 3 = true := by decide +kernel
private theorem line19_1687 : batch plan19 1687 3 = true := by decide +kernel
private theorem line19_1690 : batch plan19 1690 3 = true := by decide +kernel
private theorem line19_1693 : batch plan19 1693 3 = true := by decide +kernel

theorem check19_40 : RangeOK plan19 1660 1696 :=
  (stitch (stitch (stitch (ofBatch line19_1660) (stitch (ofBatch line19_1663) (ofBatch line19_1666))) (stitch (ofBatch line19_1669) (stitch (ofBatch line19_1672) (ofBatch line19_1675)))) (stitch (stitch (ofBatch line19_1678) (stitch (ofBatch line19_1681) (ofBatch line19_1684))) (stitch (ofBatch line19_1687) (stitch (ofBatch line19_1690) (ofBatch line19_1693)))))

#print axioms SunPack.check19_40
end SunPack
