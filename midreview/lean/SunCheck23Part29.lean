import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1600 : batch plan23 1600 4 = true := by decide +kernel
private theorem line23_1604 : batch plan23 1604 4 = true := by decide +kernel
private theorem line23_1608 : batch plan23 1608 4 = true := by decide +kernel
private theorem line23_1612 : batch plan23 1612 4 = true := by decide +kernel
private theorem line23_1616 : batch plan23 1616 4 = true := by decide +kernel
private theorem line23_1620 : batch plan23 1620 4 = true := by decide +kernel
private theorem line23_1624 : batch plan23 1624 4 = true := by decide +kernel
private theorem line23_1628 : batch plan23 1628 4 = true := by decide +kernel
private theorem line23_1632 : batch plan23 1632 4 = true := by decide +kernel
private theorem line23_1636 : batch plan23 1636 4 = true := by decide +kernel
private theorem line23_1640 : batch plan23 1640 4 = true := by decide +kernel
private theorem line23_1644 : batch plan23 1644 4 = true := by decide +kernel

theorem check23_29 : RangeOK plan23 1600 1648 :=
  (stitch (stitch (stitch (ofBatch line23_1600) (stitch (ofBatch line23_1604) (ofBatch line23_1608))) (stitch (ofBatch line23_1612) (stitch (ofBatch line23_1616) (ofBatch line23_1620)))) (stitch (stitch (ofBatch line23_1624) (stitch (ofBatch line23_1628) (ofBatch line23_1632))) (stitch (ofBatch line23_1636) (stitch (ofBatch line23_1640) (ofBatch line23_1644)))))

#print axioms SunPack.check23_29
end SunPack
