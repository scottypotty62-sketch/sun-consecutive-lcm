import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2800 : batch thin20 2800 4 = true := by decide +kernel
private theorem line20_2804 : batch thin20 2804 4 = true := by decide +kernel
private theorem line20_2808 : batch thin20 2808 4 = true := by decide +kernel
private theorem line20_2812 : batch thin20 2812 4 = true := by decide +kernel
private theorem line20_2816 : batch thin20 2816 4 = true := by decide +kernel
private theorem line20_2820 : batch thin20 2820 4 = true := by decide +kernel
private theorem line20_2824 : batch thin20 2824 4 = true := by decide +kernel
private theorem line20_2828 : batch thin20 2828 4 = true := by decide +kernel
private theorem line20_2832 : batch thin20 2832 4 = true := by decide +kernel
private theorem line20_2836 : batch thin20 2836 4 = true := by decide +kernel

theorem check20_65 : RangeOK thin20 2800 2840 :=
  (stitch (stitch (stitch (ofBatch line20_2800) (ofBatch line20_2804)) (stitch (ofBatch line20_2808) (stitch (ofBatch line20_2812) (ofBatch line20_2816)))) (stitch (stitch (ofBatch line20_2820) (ofBatch line20_2824)) (stitch (ofBatch line20_2828) (stitch (ofBatch line20_2832) (ofBatch line20_2836)))))

#print axioms SunPack.check20_65
end SunPack
