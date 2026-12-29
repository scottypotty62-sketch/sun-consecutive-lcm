import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_724 : batch plan19 724 3 = true := by decide +kernel
private theorem line19_727 : batch plan19 727 3 = true := by decide +kernel
private theorem line19_730 : batch plan19 730 3 = true := by decide +kernel
private theorem line19_733 : batch plan19 733 3 = true := by decide +kernel
private theorem line19_736 : batch plan19 736 3 = true := by decide +kernel
private theorem line19_739 : batch plan19 739 3 = true := by decide +kernel
private theorem line19_742 : batch plan19 742 3 = true := by decide +kernel
private theorem line19_745 : batch plan19 745 3 = true := by decide +kernel
private theorem line19_748 : batch plan19 748 3 = true := by decide +kernel
private theorem line19_751 : batch plan19 751 3 = true := by decide +kernel
private theorem line19_754 : batch plan19 754 3 = true := by decide +kernel
private theorem line19_757 : batch plan19 757 3 = true := by decide +kernel

theorem check19_14 : RangeOK plan19 724 760 :=
  (stitch (stitch (stitch (ofBatch line19_724) (stitch (ofBatch line19_727) (ofBatch line19_730))) (stitch (ofBatch line19_733) (stitch (ofBatch line19_736) (ofBatch line19_739)))) (stitch (stitch (ofBatch line19_742) (stitch (ofBatch line19_745) (ofBatch line19_748))) (stitch (ofBatch line19_751) (stitch (ofBatch line19_754) (ofBatch line19_757)))))

#print axioms SunPack.check19_14
end SunPack
