import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1552 : batch plan19 1552 3 = true := by decide +kernel
private theorem line19_1555 : batch plan19 1555 3 = true := by decide +kernel
private theorem line19_1558 : batch plan19 1558 3 = true := by decide +kernel
private theorem line19_1561 : batch plan19 1561 3 = true := by decide +kernel
private theorem line19_1564 : batch plan19 1564 3 = true := by decide +kernel
private theorem line19_1567 : batch plan19 1567 3 = true := by decide +kernel
private theorem line19_1570 : batch plan19 1570 3 = true := by decide +kernel
private theorem line19_1573 : batch plan19 1573 3 = true := by decide +kernel
private theorem line19_1576 : batch plan19 1576 3 = true := by decide +kernel
private theorem line19_1579 : batch plan19 1579 3 = true := by decide +kernel
private theorem line19_1582 : batch plan19 1582 3 = true := by decide +kernel
private theorem line19_1585 : batch plan19 1585 3 = true := by decide +kernel

theorem check19_37 : RangeOK plan19 1552 1588 :=
  (stitch (stitch (stitch (ofBatch line19_1552) (stitch (ofBatch line19_1555) (ofBatch line19_1558))) (stitch (ofBatch line19_1561) (stitch (ofBatch line19_1564) (ofBatch line19_1567)))) (stitch (stitch (ofBatch line19_1570) (stitch (ofBatch line19_1573) (ofBatch line19_1576))) (stitch (ofBatch line19_1579) (stitch (ofBatch line19_1582) (ofBatch line19_1585)))))

#print axioms SunPack.check19_37
end SunPack
