import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1600 : batch thin20 1600 4 = true := by decide +kernel
private theorem line20_1604 : batch thin20 1604 4 = true := by decide +kernel
private theorem line20_1608 : batch thin20 1608 4 = true := by decide +kernel
private theorem line20_1612 : batch thin20 1612 4 = true := by decide +kernel
private theorem line20_1616 : batch thin20 1616 4 = true := by decide +kernel
private theorem line20_1620 : batch thin20 1620 4 = true := by decide +kernel
private theorem line20_1624 : batch thin20 1624 4 = true := by decide +kernel
private theorem line20_1628 : batch thin20 1628 4 = true := by decide +kernel
private theorem line20_1632 : batch thin20 1632 4 = true := by decide +kernel
private theorem line20_1636 : batch thin20 1636 4 = true := by decide +kernel

theorem check20_35 : RangeOK thin20 1600 1640 :=
  (stitch (stitch (stitch (ofBatch line20_1600) (ofBatch line20_1604)) (stitch (ofBatch line20_1608) (stitch (ofBatch line20_1612) (ofBatch line20_1616)))) (stitch (stitch (ofBatch line20_1620) (ofBatch line20_1624)) (stitch (ofBatch line20_1628) (stitch (ofBatch line20_1632) (ofBatch line20_1636)))))

#print axioms SunPack.check20_35
end SunPack
