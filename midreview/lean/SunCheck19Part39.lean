import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1624 : batch plan19 1624 3 = true := by decide +kernel
private theorem line19_1627 : batch plan19 1627 3 = true := by decide +kernel
private theorem line19_1630 : batch plan19 1630 3 = true := by decide +kernel
private theorem line19_1633 : batch plan19 1633 3 = true := by decide +kernel
private theorem line19_1636 : batch plan19 1636 3 = true := by decide +kernel
private theorem line19_1639 : batch plan19 1639 3 = true := by decide +kernel
private theorem line19_1642 : batch plan19 1642 3 = true := by decide +kernel
private theorem line19_1645 : batch plan19 1645 3 = true := by decide +kernel
private theorem line19_1648 : batch plan19 1648 3 = true := by decide +kernel
private theorem line19_1651 : batch plan19 1651 3 = true := by decide +kernel
private theorem line19_1654 : batch plan19 1654 3 = true := by decide +kernel
private theorem line19_1657 : batch plan19 1657 3 = true := by decide +kernel

theorem check19_39 : RangeOK plan19 1624 1660 :=
  (stitch (stitch (stitch (ofBatch line19_1624) (stitch (ofBatch line19_1627) (ofBatch line19_1630))) (stitch (ofBatch line19_1633) (stitch (ofBatch line19_1636) (ofBatch line19_1639)))) (stitch (stitch (ofBatch line19_1642) (stitch (ofBatch line19_1645) (ofBatch line19_1648))) (stitch (ofBatch line19_1651) (stitch (ofBatch line19_1654) (ofBatch line19_1657)))))

#print axioms SunPack.check19_39
end SunPack
