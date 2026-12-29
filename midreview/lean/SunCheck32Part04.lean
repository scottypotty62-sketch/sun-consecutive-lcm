import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_656 : batch plan32 656 4 = true := by decide +kernel
private theorem line32_660 : batch plan32 660 4 = true := by decide +kernel
private theorem line32_664 : batch plan32 664 4 = true := by decide +kernel
private theorem line32_668 : batch plan32 668 4 = true := by decide +kernel
private theorem line32_672 : batch plan32 672 4 = true := by decide +kernel
private theorem line32_676 : batch plan32 676 4 = true := by decide +kernel
private theorem line32_680 : batch plan32 680 4 = true := by decide +kernel
private theorem line32_684 : batch plan32 684 4 = true := by decide +kernel
private theorem line32_688 : batch plan32 688 4 = true := by decide +kernel
private theorem line32_692 : batch plan32 692 4 = true := by decide +kernel
private theorem line32_696 : batch plan32 696 4 = true := by decide +kernel
private theorem line32_700 : batch plan32 700 4 = true := by decide +kernel

theorem check32_4 : RangeOK plan32 656 704 :=
  (stitch (stitch (stitch (ofBatch line32_656) (stitch (ofBatch line32_660) (ofBatch line32_664))) (stitch (ofBatch line32_668) (stitch (ofBatch line32_672) (ofBatch line32_676)))) (stitch (stitch (ofBatch line32_680) (stitch (ofBatch line32_684) (ofBatch line32_688))) (stitch (ofBatch line32_692) (stitch (ofBatch line32_696) (ofBatch line32_700)))))

#print axioms SunPack.check32_4
end SunPack
