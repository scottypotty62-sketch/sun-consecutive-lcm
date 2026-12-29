import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2816 : batch plan32 2816 4 = true := by decide +kernel
private theorem line32_2820 : batch plan32 2820 4 = true := by decide +kernel
private theorem line32_2824 : batch plan32 2824 4 = true := by decide +kernel
private theorem line32_2828 : batch plan32 2828 4 = true := by decide +kernel
private theorem line32_2832 : batch plan32 2832 4 = true := by decide +kernel
private theorem line32_2836 : batch plan32 2836 4 = true := by decide +kernel
private theorem line32_2840 : batch plan32 2840 4 = true := by decide +kernel
private theorem line32_2844 : batch plan32 2844 4 = true := by decide +kernel
private theorem line32_2848 : batch plan32 2848 4 = true := by decide +kernel
private theorem line32_2852 : batch plan32 2852 4 = true := by decide +kernel
private theorem line32_2856 : batch plan32 2856 4 = true := by decide +kernel
private theorem line32_2860 : batch plan32 2860 4 = true := by decide +kernel

theorem check32_49 : RangeOK plan32 2816 2864 :=
  (stitch (stitch (stitch (ofBatch line32_2816) (stitch (ofBatch line32_2820) (ofBatch line32_2824))) (stitch (ofBatch line32_2828) (stitch (ofBatch line32_2832) (ofBatch line32_2836)))) (stitch (stitch (ofBatch line32_2840) (stitch (ofBatch line32_2844) (ofBatch line32_2848))) (stitch (ofBatch line32_2852) (stitch (ofBatch line32_2856) (ofBatch line32_2860)))))

#print axioms SunPack.check32_49
end SunPack
