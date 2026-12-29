import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1696 : batch plan18 1696 4 = true := by decide +kernel
private theorem line18_1700 : batch plan18 1700 4 = true := by decide +kernel
private theorem line18_1704 : batch plan18 1704 4 = true := by decide +kernel
private theorem line18_1708 : batch plan18 1708 4 = true := by decide +kernel
private theorem line18_1712 : batch plan18 1712 4 = true := by decide +kernel
private theorem line18_1716 : batch plan18 1716 4 = true := by decide +kernel
private theorem line18_1720 : batch plan18 1720 4 = true := by decide +kernel
private theorem line18_1724 : batch plan18 1724 4 = true := by decide +kernel
private theorem line18_1728 : batch plan18 1728 4 = true := by decide +kernel
private theorem line18_1732 : batch plan18 1732 4 = true := by decide +kernel
private theorem line18_1736 : batch plan18 1736 4 = true := by decide +kernel
private theorem line18_1740 : batch plan18 1740 4 = true := by decide +kernel

theorem check18_31 : RangeOK plan18 1696 1744 :=
  (stitch (stitch (stitch (ofBatch line18_1696) (stitch (ofBatch line18_1700) (ofBatch line18_1704))) (stitch (ofBatch line18_1708) (stitch (ofBatch line18_1712) (ofBatch line18_1716)))) (stitch (stitch (ofBatch line18_1720) (stitch (ofBatch line18_1724) (ofBatch line18_1728))) (stitch (ofBatch line18_1732) (stitch (ofBatch line18_1736) (ofBatch line18_1740)))))

#print axioms SunPack.check18_31
end SunPack
