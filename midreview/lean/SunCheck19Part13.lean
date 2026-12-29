import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_688 : batch plan19 688 3 = true := by decide +kernel
private theorem line19_691 : batch plan19 691 3 = true := by decide +kernel
private theorem line19_694 : batch plan19 694 3 = true := by decide +kernel
private theorem line19_697 : batch plan19 697 3 = true := by decide +kernel
private theorem line19_700 : batch plan19 700 3 = true := by decide +kernel
private theorem line19_703 : batch plan19 703 3 = true := by decide +kernel
private theorem line19_706 : batch plan19 706 3 = true := by decide +kernel
private theorem line19_709 : batch plan19 709 3 = true := by decide +kernel
private theorem line19_712 : batch plan19 712 3 = true := by decide +kernel
private theorem line19_715 : batch plan19 715 3 = true := by decide +kernel
private theorem line19_718 : batch plan19 718 3 = true := by decide +kernel
private theorem line19_721 : batch plan19 721 3 = true := by decide +kernel

theorem check19_13 : RangeOK plan19 688 724 :=
  (stitch (stitch (stitch (ofBatch line19_688) (stitch (ofBatch line19_691) (ofBatch line19_694))) (stitch (ofBatch line19_697) (stitch (ofBatch line19_700) (ofBatch line19_703)))) (stitch (stitch (ofBatch line19_706) (stitch (ofBatch line19_709) (ofBatch line19_712))) (stitch (ofBatch line19_715) (stitch (ofBatch line19_718) (ofBatch line19_721)))))

#print axioms SunPack.check19_13
end SunPack
