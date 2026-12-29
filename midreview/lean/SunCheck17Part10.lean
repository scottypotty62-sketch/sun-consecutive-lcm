import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_688 : batch plan17 688 4 = true := by decide +kernel
private theorem line17_692 : batch plan17 692 4 = true := by decide +kernel
private theorem line17_696 : batch plan17 696 4 = true := by decide +kernel
private theorem line17_700 : batch plan17 700 4 = true := by decide +kernel
private theorem line17_704 : batch plan17 704 4 = true := by decide +kernel
private theorem line17_708 : batch plan17 708 4 = true := by decide +kernel
private theorem line17_712 : batch plan17 712 4 = true := by decide +kernel
private theorem line17_716 : batch plan17 716 4 = true := by decide +kernel
private theorem line17_720 : batch plan17 720 4 = true := by decide +kernel
private theorem line17_724 : batch plan17 724 4 = true := by decide +kernel
private theorem line17_728 : batch plan17 728 4 = true := by decide +kernel
private theorem line17_732 : batch plan17 732 4 = true := by decide +kernel

theorem check17_10 : RangeOK plan17 688 736 :=
  (stitch (stitch (stitch (ofBatch line17_688) (stitch (ofBatch line17_692) (ofBatch line17_696))) (stitch (ofBatch line17_700) (stitch (ofBatch line17_704) (ofBatch line17_708)))) (stitch (stitch (ofBatch line17_712) (stitch (ofBatch line17_716) (ofBatch line17_720))) (stitch (ofBatch line17_724) (stitch (ofBatch line17_728) (ofBatch line17_732)))))

#print axioms SunPack.check17_10
end SunPack
