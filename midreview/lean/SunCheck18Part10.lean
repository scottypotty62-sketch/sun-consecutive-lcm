import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_688 : batch plan18 688 4 = true := by decide +kernel
private theorem line18_692 : batch plan18 692 4 = true := by decide +kernel
private theorem line18_696 : batch plan18 696 4 = true := by decide +kernel
private theorem line18_700 : batch plan18 700 4 = true := by decide +kernel
private theorem line18_704 : batch plan18 704 4 = true := by decide +kernel
private theorem line18_708 : batch plan18 708 4 = true := by decide +kernel
private theorem line18_712 : batch plan18 712 4 = true := by decide +kernel
private theorem line18_716 : batch plan18 716 4 = true := by decide +kernel
private theorem line18_720 : batch plan18 720 4 = true := by decide +kernel
private theorem line18_724 : batch plan18 724 4 = true := by decide +kernel
private theorem line18_728 : batch plan18 728 4 = true := by decide +kernel
private theorem line18_732 : batch plan18 732 4 = true := by decide +kernel

theorem check18_10 : RangeOK plan18 688 736 :=
  (stitch (stitch (stitch (ofBatch line18_688) (stitch (ofBatch line18_692) (ofBatch line18_696))) (stitch (ofBatch line18_700) (stitch (ofBatch line18_704) (ofBatch line18_708)))) (stitch (stitch (ofBatch line18_712) (stitch (ofBatch line18_716) (ofBatch line18_720))) (stitch (ofBatch line18_724) (stitch (ofBatch line18_728) (ofBatch line18_732)))))

#print axioms SunPack.check18_10
end SunPack
