import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2840 : batch thin20 2840 4 = true := by decide +kernel
private theorem line20_2844 : batch thin20 2844 4 = true := by decide +kernel
private theorem line20_2848 : batch thin20 2848 4 = true := by decide +kernel
private theorem line20_2852 : batch thin20 2852 4 = true := by decide +kernel
private theorem line20_2856 : batch thin20 2856 4 = true := by decide +kernel
private theorem line20_2860 : batch thin20 2860 4 = true := by decide +kernel
private theorem line20_2864 : batch thin20 2864 4 = true := by decide +kernel
private theorem line20_2868 : batch thin20 2868 4 = true := by decide +kernel
private theorem line20_2872 : batch thin20 2872 4 = true := by decide +kernel
private theorem line20_2876 : batch thin20 2876 4 = true := by decide +kernel

theorem check20_66 : RangeOK thin20 2840 2880 :=
  (stitch (stitch (stitch (ofBatch line20_2840) (ofBatch line20_2844)) (stitch (ofBatch line20_2848) (stitch (ofBatch line20_2852) (ofBatch line20_2856)))) (stitch (stitch (ofBatch line20_2860) (ofBatch line20_2864)) (stitch (ofBatch line20_2868) (stitch (ofBatch line20_2872) (ofBatch line20_2876)))))

#print axioms SunPack.check20_66
end SunPack
