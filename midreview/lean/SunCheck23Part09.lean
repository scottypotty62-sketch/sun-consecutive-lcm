import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_640 : batch plan23 640 4 = true := by decide +kernel
private theorem line23_644 : batch plan23 644 4 = true := by decide +kernel
private theorem line23_648 : batch plan23 648 4 = true := by decide +kernel
private theorem line23_652 : batch plan23 652 4 = true := by decide +kernel
private theorem line23_656 : batch plan23 656 4 = true := by decide +kernel
private theorem line23_660 : batch plan23 660 4 = true := by decide +kernel
private theorem line23_664 : batch plan23 664 4 = true := by decide +kernel
private theorem line23_668 : batch plan23 668 4 = true := by decide +kernel
private theorem line23_672 : batch plan23 672 4 = true := by decide +kernel
private theorem line23_676 : batch plan23 676 4 = true := by decide +kernel
private theorem line23_680 : batch plan23 680 4 = true := by decide +kernel
private theorem line23_684 : batch plan23 684 4 = true := by decide +kernel

theorem check23_9 : RangeOK plan23 640 688 :=
  (stitch (stitch (stitch (ofBatch line23_640) (stitch (ofBatch line23_644) (ofBatch line23_648))) (stitch (ofBatch line23_652) (stitch (ofBatch line23_656) (ofBatch line23_660)))) (stitch (stitch (ofBatch line23_664) (stitch (ofBatch line23_668) (ofBatch line23_672))) (stitch (ofBatch line23_676) (stitch (ofBatch line23_680) (ofBatch line23_684)))))

#print axioms SunPack.check23_9
end SunPack
