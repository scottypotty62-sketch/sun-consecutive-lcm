import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1616 : batch plan32 1616 4 = true := by decide +kernel
private theorem line32_1620 : batch plan32 1620 4 = true := by decide +kernel
private theorem line32_1624 : batch plan32 1624 4 = true := by decide +kernel
private theorem line32_1628 : batch plan32 1628 4 = true := by decide +kernel
private theorem line32_1632 : batch plan32 1632 4 = true := by decide +kernel
private theorem line32_1636 : batch plan32 1636 4 = true := by decide +kernel
private theorem line32_1640 : batch plan32 1640 4 = true := by decide +kernel
private theorem line32_1644 : batch plan32 1644 4 = true := by decide +kernel
private theorem line32_1648 : batch plan32 1648 4 = true := by decide +kernel
private theorem line32_1652 : batch plan32 1652 4 = true := by decide +kernel
private theorem line32_1656 : batch plan32 1656 4 = true := by decide +kernel
private theorem line32_1660 : batch plan32 1660 4 = true := by decide +kernel

theorem check32_24 : RangeOK plan32 1616 1664 :=
  (stitch (stitch (stitch (ofBatch line32_1616) (stitch (ofBatch line32_1620) (ofBatch line32_1624))) (stitch (ofBatch line32_1628) (stitch (ofBatch line32_1632) (ofBatch line32_1636)))) (stitch (stitch (ofBatch line32_1640) (stitch (ofBatch line32_1644) (ofBatch line32_1648))) (stitch (ofBatch line32_1652) (stitch (ofBatch line32_1656) (ofBatch line32_1660)))))

#print axioms SunPack.check32_24
end SunPack
