import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_688 : batch plan17weak 688 4 = true := by decide +kernel
private theorem line17weak_692 : batch plan17weak 692 4 = true := by decide +kernel
private theorem line17weak_696 : batch plan17weak 696 4 = true := by decide +kernel
private theorem line17weak_700 : batch plan17weak 700 4 = true := by decide +kernel
private theorem line17weak_704 : batch plan17weak 704 4 = true := by decide +kernel
private theorem line17weak_708 : batch plan17weak 708 4 = true := by decide +kernel
private theorem line17weak_712 : batch plan17weak 712 4 = true := by decide +kernel
private theorem line17weak_716 : batch plan17weak 716 4 = true := by decide +kernel
private theorem line17weak_720 : batch plan17weak 720 4 = true := by decide +kernel
private theorem line17weak_724 : batch plan17weak 724 4 = true := by decide +kernel
private theorem line17weak_728 : batch plan17weak 728 4 = true := by decide +kernel
private theorem line17weak_732 : batch plan17weak 732 4 = true := by decide +kernel

theorem check17weak_10 : RangeOK plan17weak 688 736 :=
  (stitch (stitch (stitch (ofBatch line17weak_688) (stitch (ofBatch line17weak_692) (ofBatch line17weak_696))) (stitch (ofBatch line17weak_700) (stitch (ofBatch line17weak_704) (ofBatch line17weak_708)))) (stitch (stitch (ofBatch line17weak_712) (stitch (ofBatch line17weak_716) (ofBatch line17weak_720))) (stitch (ofBatch line17weak_724) (stitch (ofBatch line17weak_728) (ofBatch line17weak_732)))))

#print axioms SunPack.check17weak_10
end SunPack
