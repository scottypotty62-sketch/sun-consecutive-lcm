import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2740 : batch plan19 2740 3 = true := by decide +kernel
private theorem line19_2743 : batch plan19 2743 3 = true := by decide +kernel
private theorem line19_2746 : batch plan19 2746 3 = true := by decide +kernel
private theorem line19_2749 : batch plan19 2749 3 = true := by decide +kernel
private theorem line19_2752 : batch plan19 2752 3 = true := by decide +kernel
private theorem line19_2755 : batch plan19 2755 3 = true := by decide +kernel
private theorem line19_2758 : batch plan19 2758 3 = true := by decide +kernel
private theorem line19_2761 : batch plan19 2761 3 = true := by decide +kernel
private theorem line19_2764 : batch plan19 2764 3 = true := by decide +kernel
private theorem line19_2767 : batch plan19 2767 3 = true := by decide +kernel
private theorem line19_2770 : batch plan19 2770 3 = true := by decide +kernel
private theorem line19_2773 : batch plan19 2773 3 = true := by decide +kernel

theorem check19_70 : RangeOK plan19 2740 2776 :=
  (stitch (stitch (stitch (ofBatch line19_2740) (stitch (ofBatch line19_2743) (ofBatch line19_2746))) (stitch (ofBatch line19_2749) (stitch (ofBatch line19_2752) (ofBatch line19_2755)))) (stitch (stitch (ofBatch line19_2758) (stitch (ofBatch line19_2761) (ofBatch line19_2764))) (stitch (ofBatch line19_2767) (stitch (ofBatch line19_2770) (ofBatch line19_2773)))))

#print axioms SunPack.check19_70
end SunPack
