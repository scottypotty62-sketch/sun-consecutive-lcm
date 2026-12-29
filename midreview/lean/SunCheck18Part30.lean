import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1648 : batch plan18 1648 4 = true := by decide +kernel
private theorem line18_1652 : batch plan18 1652 4 = true := by decide +kernel
private theorem line18_1656 : batch plan18 1656 4 = true := by decide +kernel
private theorem line18_1660 : batch plan18 1660 4 = true := by decide +kernel
private theorem line18_1664 : batch plan18 1664 4 = true := by decide +kernel
private theorem line18_1668 : batch plan18 1668 4 = true := by decide +kernel
private theorem line18_1672 : batch plan18 1672 4 = true := by decide +kernel
private theorem line18_1676 : batch plan18 1676 4 = true := by decide +kernel
private theorem line18_1680 : batch plan18 1680 4 = true := by decide +kernel
private theorem line18_1684 : batch plan18 1684 4 = true := by decide +kernel
private theorem line18_1688 : batch plan18 1688 4 = true := by decide +kernel
private theorem line18_1692 : batch plan18 1692 4 = true := by decide +kernel

theorem check18_30 : RangeOK plan18 1648 1696 :=
  (stitch (stitch (stitch (ofBatch line18_1648) (stitch (ofBatch line18_1652) (ofBatch line18_1656))) (stitch (ofBatch line18_1660) (stitch (ofBatch line18_1664) (ofBatch line18_1668)))) (stitch (stitch (ofBatch line18_1672) (stitch (ofBatch line18_1676) (ofBatch line18_1680))) (stitch (ofBatch line18_1684) (stitch (ofBatch line18_1688) (ofBatch line18_1692)))))

#print axioms SunPack.check18_30
end SunPack
