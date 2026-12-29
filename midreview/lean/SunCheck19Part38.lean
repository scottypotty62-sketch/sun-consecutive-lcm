import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1588 : batch plan19 1588 3 = true := by decide +kernel
private theorem line19_1591 : batch plan19 1591 3 = true := by decide +kernel
private theorem line19_1594 : batch plan19 1594 3 = true := by decide +kernel
private theorem line19_1597 : batch plan19 1597 3 = true := by decide +kernel
private theorem line19_1600 : batch plan19 1600 3 = true := by decide +kernel
private theorem line19_1603 : batch plan19 1603 3 = true := by decide +kernel
private theorem line19_1606 : batch plan19 1606 3 = true := by decide +kernel
private theorem line19_1609 : batch plan19 1609 3 = true := by decide +kernel
private theorem line19_1612 : batch plan19 1612 3 = true := by decide +kernel
private theorem line19_1615 : batch plan19 1615 3 = true := by decide +kernel
private theorem line19_1618 : batch plan19 1618 3 = true := by decide +kernel
private theorem line19_1621 : batch plan19 1621 3 = true := by decide +kernel

theorem check19_38 : RangeOK plan19 1588 1624 :=
  (stitch (stitch (stitch (ofBatch line19_1588) (stitch (ofBatch line19_1591) (ofBatch line19_1594))) (stitch (ofBatch line19_1597) (stitch (ofBatch line19_1600) (ofBatch line19_1603)))) (stitch (stitch (ofBatch line19_1606) (stitch (ofBatch line19_1609) (ofBatch line19_1612))) (stitch (ofBatch line19_1615) (stitch (ofBatch line19_1618) (ofBatch line19_1621)))))

#print axioms SunPack.check19_38
end SunPack
