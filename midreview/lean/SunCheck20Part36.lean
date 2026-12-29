import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1640 : batch thin20 1640 4 = true := by decide +kernel
private theorem line20_1644 : batch thin20 1644 4 = true := by decide +kernel
private theorem line20_1648 : batch thin20 1648 4 = true := by decide +kernel
private theorem line20_1652 : batch thin20 1652 4 = true := by decide +kernel
private theorem line20_1656 : batch thin20 1656 4 = true := by decide +kernel
private theorem line20_1660 : batch thin20 1660 4 = true := by decide +kernel
private theorem line20_1664 : batch thin20 1664 4 = true := by decide +kernel
private theorem line20_1668 : batch thin20 1668 4 = true := by decide +kernel
private theorem line20_1672 : batch thin20 1672 4 = true := by decide +kernel
private theorem line20_1676 : batch thin20 1676 4 = true := by decide +kernel

theorem check20_36 : RangeOK thin20 1640 1680 :=
  (stitch (stitch (stitch (ofBatch line20_1640) (ofBatch line20_1644)) (stitch (ofBatch line20_1648) (stitch (ofBatch line20_1652) (ofBatch line20_1656)))) (stitch (stitch (ofBatch line20_1660) (ofBatch line20_1664)) (stitch (ofBatch line20_1668) (stitch (ofBatch line20_1672) (ofBatch line20_1676)))))

#print axioms SunPack.check20_36
end SunPack
