import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2704 : batch plan19 2704 3 = true := by decide +kernel
private theorem line19_2707 : batch plan19 2707 3 = true := by decide +kernel
private theorem line19_2710 : batch plan19 2710 3 = true := by decide +kernel
private theorem line19_2713 : batch plan19 2713 3 = true := by decide +kernel
private theorem line19_2716 : batch plan19 2716 3 = true := by decide +kernel
private theorem line19_2719 : batch plan19 2719 3 = true := by decide +kernel
private theorem line19_2722 : batch plan19 2722 3 = true := by decide +kernel
private theorem line19_2725 : batch plan19 2725 3 = true := by decide +kernel
private theorem line19_2728 : batch plan19 2728 3 = true := by decide +kernel
private theorem line19_2731 : batch plan19 2731 3 = true := by decide +kernel
private theorem line19_2734 : batch plan19 2734 3 = true := by decide +kernel
private theorem line19_2737 : batch plan19 2737 3 = true := by decide +kernel

theorem check19_69 : RangeOK plan19 2704 2740 :=
  (stitch (stitch (stitch (ofBatch line19_2704) (stitch (ofBatch line19_2707) (ofBatch line19_2710))) (stitch (ofBatch line19_2713) (stitch (ofBatch line19_2716) (ofBatch line19_2719)))) (stitch (stitch (ofBatch line19_2722) (stitch (ofBatch line19_2725) (ofBatch line19_2728))) (stitch (ofBatch line19_2731) (stitch (ofBatch line19_2734) (ofBatch line19_2737)))))

#print axioms SunPack.check19_69
end SunPack
