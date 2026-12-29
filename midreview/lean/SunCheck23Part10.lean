import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_688 : batch plan23 688 4 = true := by decide +kernel
private theorem line23_692 : batch plan23 692 4 = true := by decide +kernel
private theorem line23_696 : batch plan23 696 4 = true := by decide +kernel
private theorem line23_700 : batch plan23 700 4 = true := by decide +kernel
private theorem line23_704 : batch plan23 704 4 = true := by decide +kernel
private theorem line23_708 : batch plan23 708 4 = true := by decide +kernel
private theorem line23_712 : batch plan23 712 4 = true := by decide +kernel
private theorem line23_716 : batch plan23 716 4 = true := by decide +kernel
private theorem line23_720 : batch plan23 720 4 = true := by decide +kernel
private theorem line23_724 : batch plan23 724 4 = true := by decide +kernel
private theorem line23_728 : batch plan23 728 4 = true := by decide +kernel
private theorem line23_732 : batch plan23 732 4 = true := by decide +kernel

theorem check23_10 : RangeOK plan23 688 736 :=
  (stitch (stitch (stitch (ofBatch line23_688) (stitch (ofBatch line23_692) (ofBatch line23_696))) (stitch (ofBatch line23_700) (stitch (ofBatch line23_704) (ofBatch line23_708)))) (stitch (stitch (ofBatch line23_712) (stitch (ofBatch line23_716) (ofBatch line23_720))) (stitch (ofBatch line23_724) (stitch (ofBatch line23_728) (ofBatch line23_732)))))

#print axioms SunPack.check23_10
end SunPack
