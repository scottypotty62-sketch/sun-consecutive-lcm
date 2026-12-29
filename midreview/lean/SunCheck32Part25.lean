import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1664 : batch plan32 1664 4 = true := by decide +kernel
private theorem line32_1668 : batch plan32 1668 4 = true := by decide +kernel
private theorem line32_1672 : batch plan32 1672 4 = true := by decide +kernel
private theorem line32_1676 : batch plan32 1676 4 = true := by decide +kernel
private theorem line32_1680 : batch plan32 1680 4 = true := by decide +kernel
private theorem line32_1684 : batch plan32 1684 4 = true := by decide +kernel
private theorem line32_1688 : batch plan32 1688 4 = true := by decide +kernel
private theorem line32_1692 : batch plan32 1692 4 = true := by decide +kernel
private theorem line32_1696 : batch plan32 1696 4 = true := by decide +kernel
private theorem line32_1700 : batch plan32 1700 4 = true := by decide +kernel
private theorem line32_1704 : batch plan32 1704 4 = true := by decide +kernel
private theorem line32_1708 : batch plan32 1708 4 = true := by decide +kernel

theorem check32_25 : RangeOK plan32 1664 1712 :=
  (stitch (stitch (stitch (ofBatch line32_1664) (stitch (ofBatch line32_1668) (ofBatch line32_1672))) (stitch (ofBatch line32_1676) (stitch (ofBatch line32_1680) (ofBatch line32_1684)))) (stitch (stitch (ofBatch line32_1688) (stitch (ofBatch line32_1692) (ofBatch line32_1696))) (stitch (ofBatch line32_1700) (stitch (ofBatch line32_1704) (ofBatch line32_1708)))))

#print axioms SunPack.check32_25
end SunPack
