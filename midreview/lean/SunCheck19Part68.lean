import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2668 : batch plan19 2668 3 = true := by decide +kernel
private theorem line19_2671 : batch plan19 2671 3 = true := by decide +kernel
private theorem line19_2674 : batch plan19 2674 3 = true := by decide +kernel
private theorem line19_2677 : batch plan19 2677 3 = true := by decide +kernel
private theorem line19_2680 : batch plan19 2680 3 = true := by decide +kernel
private theorem line19_2683 : batch plan19 2683 3 = true := by decide +kernel
private theorem line19_2686 : batch plan19 2686 3 = true := by decide +kernel
private theorem line19_2689 : batch plan19 2689 3 = true := by decide +kernel
private theorem line19_2692 : batch plan19 2692 3 = true := by decide +kernel
private theorem line19_2695 : batch plan19 2695 3 = true := by decide +kernel
private theorem line19_2698 : batch plan19 2698 3 = true := by decide +kernel
private theorem line19_2701 : batch plan19 2701 3 = true := by decide +kernel

theorem check19_68 : RangeOK plan19 2668 2704 :=
  (stitch (stitch (stitch (ofBatch line19_2668) (stitch (ofBatch line19_2671) (ofBatch line19_2674))) (stitch (ofBatch line19_2677) (stitch (ofBatch line19_2680) (ofBatch line19_2683)))) (stitch (stitch (ofBatch line19_2686) (stitch (ofBatch line19_2689) (ofBatch line19_2692))) (stitch (ofBatch line19_2695) (stitch (ofBatch line19_2698) (ofBatch line19_2701)))))

#print axioms SunPack.check19_68
end SunPack
