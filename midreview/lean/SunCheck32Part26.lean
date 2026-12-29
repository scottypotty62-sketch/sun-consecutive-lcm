import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1712 : batch plan32 1712 4 = true := by decide +kernel
private theorem line32_1716 : batch plan32 1716 4 = true := by decide +kernel
private theorem line32_1720 : batch plan32 1720 4 = true := by decide +kernel
private theorem line32_1724 : batch plan32 1724 4 = true := by decide +kernel
private theorem line32_1728 : batch plan32 1728 4 = true := by decide +kernel
private theorem line32_1732 : batch plan32 1732 4 = true := by decide +kernel
private theorem line32_1736 : batch plan32 1736 4 = true := by decide +kernel
private theorem line32_1740 : batch plan32 1740 4 = true := by decide +kernel
private theorem line32_1744 : batch plan32 1744 4 = true := by decide +kernel
private theorem line32_1748 : batch plan32 1748 4 = true := by decide +kernel
private theorem line32_1752 : batch plan32 1752 4 = true := by decide +kernel
private theorem line32_1756 : batch plan32 1756 4 = true := by decide +kernel

theorem check32_26 : RangeOK plan32 1712 1760 :=
  (stitch (stitch (stitch (ofBatch line32_1712) (stitch (ofBatch line32_1716) (ofBatch line32_1720))) (stitch (ofBatch line32_1724) (stitch (ofBatch line32_1728) (ofBatch line32_1732)))) (stitch (stitch (ofBatch line32_1736) (stitch (ofBatch line32_1740) (ofBatch line32_1744))) (stitch (ofBatch line32_1748) (stitch (ofBatch line32_1752) (ofBatch line32_1756)))))

#print axioms SunPack.check32_26
end SunPack
