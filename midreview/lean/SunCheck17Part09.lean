import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_640 : batch plan17 640 4 = true := by decide +kernel
private theorem line17_644 : batch plan17 644 4 = true := by decide +kernel
private theorem line17_648 : batch plan17 648 4 = true := by decide +kernel
private theorem line17_652 : batch plan17 652 4 = true := by decide +kernel
private theorem line17_656 : batch plan17 656 4 = true := by decide +kernel
private theorem line17_660 : batch plan17 660 4 = true := by decide +kernel
private theorem line17_664 : batch plan17 664 4 = true := by decide +kernel
private theorem line17_668 : batch plan17 668 4 = true := by decide +kernel
private theorem line17_672 : batch plan17 672 4 = true := by decide +kernel
private theorem line17_676 : batch plan17 676 4 = true := by decide +kernel
private theorem line17_680 : batch plan17 680 4 = true := by decide +kernel
private theorem line17_684 : batch plan17 684 4 = true := by decide +kernel

theorem check17_9 : RangeOK plan17 640 688 :=
  (stitch (stitch (stitch (ofBatch line17_640) (stitch (ofBatch line17_644) (ofBatch line17_648))) (stitch (ofBatch line17_652) (stitch (ofBatch line17_656) (ofBatch line17_660)))) (stitch (stitch (ofBatch line17_664) (stitch (ofBatch line17_668) (ofBatch line17_672))) (stitch (ofBatch line17_676) (stitch (ofBatch line17_680) (ofBatch line17_684)))))

#print axioms SunPack.check17_9
end SunPack
