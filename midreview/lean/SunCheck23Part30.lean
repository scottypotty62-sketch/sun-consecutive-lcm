import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1648 : batch plan23 1648 4 = true := by decide +kernel
private theorem line23_1652 : batch plan23 1652 4 = true := by decide +kernel
private theorem line23_1656 : batch plan23 1656 4 = true := by decide +kernel
private theorem line23_1660 : batch plan23 1660 4 = true := by decide +kernel
private theorem line23_1664 : batch plan23 1664 4 = true := by decide +kernel
private theorem line23_1668 : batch plan23 1668 4 = true := by decide +kernel
private theorem line23_1672 : batch plan23 1672 4 = true := by decide +kernel
private theorem line23_1676 : batch plan23 1676 4 = true := by decide +kernel
private theorem line23_1680 : batch plan23 1680 4 = true := by decide +kernel
private theorem line23_1684 : batch plan23 1684 4 = true := by decide +kernel
private theorem line23_1688 : batch plan23 1688 4 = true := by decide +kernel
private theorem line23_1692 : batch plan23 1692 4 = true := by decide +kernel

theorem check23_30 : RangeOK plan23 1648 1696 :=
  (stitch (stitch (stitch (ofBatch line23_1648) (stitch (ofBatch line23_1652) (ofBatch line23_1656))) (stitch (ofBatch line23_1660) (stitch (ofBatch line23_1664) (ofBatch line23_1668)))) (stitch (stitch (ofBatch line23_1672) (stitch (ofBatch line23_1676) (ofBatch line23_1680))) (stitch (ofBatch line23_1684) (stitch (ofBatch line23_1688) (ofBatch line23_1692)))))

#print axioms SunPack.check23_30
end SunPack
