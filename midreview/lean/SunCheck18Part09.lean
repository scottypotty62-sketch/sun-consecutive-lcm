import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_640 : batch plan18 640 4 = true := by decide +kernel
private theorem line18_644 : batch plan18 644 4 = true := by decide +kernel
private theorem line18_648 : batch plan18 648 4 = true := by decide +kernel
private theorem line18_652 : batch plan18 652 4 = true := by decide +kernel
private theorem line18_656 : batch plan18 656 4 = true := by decide +kernel
private theorem line18_660 : batch plan18 660 4 = true := by decide +kernel
private theorem line18_664 : batch plan18 664 4 = true := by decide +kernel
private theorem line18_668 : batch plan18 668 4 = true := by decide +kernel
private theorem line18_672 : batch plan18 672 4 = true := by decide +kernel
private theorem line18_676 : batch plan18 676 4 = true := by decide +kernel
private theorem line18_680 : batch plan18 680 4 = true := by decide +kernel
private theorem line18_684 : batch plan18 684 4 = true := by decide +kernel

theorem check18_9 : RangeOK plan18 640 688 :=
  (stitch (stitch (stitch (ofBatch line18_640) (stitch (ofBatch line18_644) (ofBatch line18_648))) (stitch (ofBatch line18_652) (stitch (ofBatch line18_656) (ofBatch line18_660)))) (stitch (stitch (ofBatch line18_664) (stitch (ofBatch line18_668) (ofBatch line18_672))) (stitch (ofBatch line18_676) (stitch (ofBatch line18_680) (ofBatch line18_684)))))

#print axioms SunPack.check18_9
end SunPack
