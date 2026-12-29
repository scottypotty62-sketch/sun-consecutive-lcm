import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1600 : batch plan18 1600 4 = true := by decide +kernel
private theorem line18_1604 : batch plan18 1604 4 = true := by decide +kernel
private theorem line18_1608 : batch plan18 1608 4 = true := by decide +kernel
private theorem line18_1612 : batch plan18 1612 4 = true := by decide +kernel
private theorem line18_1616 : batch plan18 1616 4 = true := by decide +kernel
private theorem line18_1620 : batch plan18 1620 4 = true := by decide +kernel
private theorem line18_1624 : batch plan18 1624 4 = true := by decide +kernel
private theorem line18_1628 : batch plan18 1628 4 = true := by decide +kernel
private theorem line18_1632 : batch plan18 1632 4 = true := by decide +kernel
private theorem line18_1636 : batch plan18 1636 4 = true := by decide +kernel
private theorem line18_1640 : batch plan18 1640 4 = true := by decide +kernel
private theorem line18_1644 : batch plan18 1644 4 = true := by decide +kernel

theorem check18_29 : RangeOK plan18 1600 1648 :=
  (stitch (stitch (stitch (ofBatch line18_1600) (stitch (ofBatch line18_1604) (ofBatch line18_1608))) (stitch (ofBatch line18_1612) (stitch (ofBatch line18_1616) (ofBatch line18_1620)))) (stitch (stitch (ofBatch line18_1624) (stitch (ofBatch line18_1628) (ofBatch line18_1632))) (stitch (ofBatch line18_1636) (stitch (ofBatch line18_1640) (ofBatch line18_1644)))))

#print axioms SunPack.check18_29
end SunPack
