import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1696 : batch plan23 1696 4 = true := by decide +kernel
private theorem line23_1700 : batch plan23 1700 4 = true := by decide +kernel
private theorem line23_1704 : batch plan23 1704 4 = true := by decide +kernel
private theorem line23_1708 : batch plan23 1708 4 = true := by decide +kernel
private theorem line23_1712 : batch plan23 1712 4 = true := by decide +kernel
private theorem line23_1716 : batch plan23 1716 4 = true := by decide +kernel
private theorem line23_1720 : batch plan23 1720 4 = true := by decide +kernel
private theorem line23_1724 : batch plan23 1724 4 = true := by decide +kernel
private theorem line23_1728 : batch plan23 1728 4 = true := by decide +kernel
private theorem line23_1732 : batch plan23 1732 4 = true := by decide +kernel
private theorem line23_1736 : batch plan23 1736 4 = true := by decide +kernel
private theorem line23_1740 : batch plan23 1740 4 = true := by decide +kernel

theorem check23_31 : RangeOK plan23 1696 1744 :=
  (stitch (stitch (stitch (ofBatch line23_1696) (stitch (ofBatch line23_1700) (ofBatch line23_1704))) (stitch (ofBatch line23_1708) (stitch (ofBatch line23_1712) (ofBatch line23_1716)))) (stitch (stitch (ofBatch line23_1720) (stitch (ofBatch line23_1724) (ofBatch line23_1728))) (stitch (ofBatch line23_1732) (stitch (ofBatch line23_1736) (ofBatch line23_1740)))))

#print axioms SunPack.check23_31
end SunPack
