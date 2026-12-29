import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_640 : batch plan17weak 640 4 = true := by decide +kernel
private theorem line17weak_644 : batch plan17weak 644 4 = true := by decide +kernel
private theorem line17weak_648 : batch plan17weak 648 4 = true := by decide +kernel
private theorem line17weak_652 : batch plan17weak 652 4 = true := by decide +kernel
private theorem line17weak_656 : batch plan17weak 656 4 = true := by decide +kernel
private theorem line17weak_660 : batch plan17weak 660 4 = true := by decide +kernel
private theorem line17weak_664 : batch plan17weak 664 4 = true := by decide +kernel
private theorem line17weak_668 : batch plan17weak 668 4 = true := by decide +kernel
private theorem line17weak_672 : batch plan17weak 672 4 = true := by decide +kernel
private theorem line17weak_676 : batch plan17weak 676 4 = true := by decide +kernel
private theorem line17weak_680 : batch plan17weak 680 4 = true := by decide +kernel
private theorem line17weak_684 : batch plan17weak 684 4 = true := by decide +kernel

theorem check17weak_9 : RangeOK plan17weak 640 688 :=
  (stitch (stitch (stitch (ofBatch line17weak_640) (stitch (ofBatch line17weak_644) (ofBatch line17weak_648))) (stitch (ofBatch line17weak_652) (stitch (ofBatch line17weak_656) (ofBatch line17weak_660)))) (stitch (stitch (ofBatch line17weak_664) (stitch (ofBatch line17weak_668) (ofBatch line17weak_672))) (stitch (ofBatch line17weak_676) (stitch (ofBatch line17weak_680) (ofBatch line17weak_684)))))

#print axioms SunPack.check17weak_9
end SunPack
