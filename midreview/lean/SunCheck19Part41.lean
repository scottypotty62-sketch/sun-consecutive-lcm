import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1696 : batch plan19 1696 3 = true := by decide +kernel
private theorem line19_1699 : batch plan19 1699 3 = true := by decide +kernel
private theorem line19_1702 : batch plan19 1702 3 = true := by decide +kernel
private theorem line19_1705 : batch plan19 1705 3 = true := by decide +kernel
private theorem line19_1708 : batch plan19 1708 3 = true := by decide +kernel
private theorem line19_1711 : batch plan19 1711 3 = true := by decide +kernel
private theorem line19_1714 : batch plan19 1714 3 = true := by decide +kernel
private theorem line19_1717 : batch plan19 1717 3 = true := by decide +kernel
private theorem line19_1720 : batch plan19 1720 3 = true := by decide +kernel
private theorem line19_1723 : batch plan19 1723 3 = true := by decide +kernel
private theorem line19_1726 : batch plan19 1726 3 = true := by decide +kernel
private theorem line19_1729 : batch plan19 1729 3 = true := by decide +kernel

theorem check19_41 : RangeOK plan19 1696 1732 :=
  (stitch (stitch (stitch (ofBatch line19_1696) (stitch (ofBatch line19_1699) (ofBatch line19_1702))) (stitch (ofBatch line19_1705) (stitch (ofBatch line19_1708) (ofBatch line19_1711)))) (stitch (stitch (ofBatch line19_1714) (stitch (ofBatch line19_1717) (ofBatch line19_1720))) (stitch (ofBatch line19_1723) (stitch (ofBatch line19_1726) (ofBatch line19_1729)))))

#print axioms SunPack.check19_41
end SunPack
