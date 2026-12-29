import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2920 : batch plan19 2920 3 = true := by decide +kernel
private theorem line19_2923 : batch plan19 2923 3 = true := by decide +kernel
private theorem line19_2926 : batch plan19 2926 3 = true := by decide +kernel
private theorem line19_2929 : batch plan19 2929 3 = true := by decide +kernel
private theorem line19_2932 : batch plan19 2932 3 = true := by decide +kernel
private theorem line19_2935 : batch plan19 2935 3 = true := by decide +kernel
private theorem line19_2938 : batch plan19 2938 3 = true := by decide +kernel
private theorem line19_2941 : batch plan19 2941 3 = true := by decide +kernel
private theorem line19_2944 : batch plan19 2944 3 = true := by decide +kernel
private theorem line19_2947 : batch plan19 2947 3 = true := by decide +kernel
private theorem line19_2950 : batch plan19 2950 3 = true := by decide +kernel
private theorem line19_2953 : batch plan19 2953 3 = true := by decide +kernel

theorem check19_75 : RangeOK plan19 2920 2956 :=
  (stitch (stitch (stitch (ofBatch line19_2920) (stitch (ofBatch line19_2923) (ofBatch line19_2926))) (stitch (ofBatch line19_2929) (stitch (ofBatch line19_2932) (ofBatch line19_2935)))) (stitch (stitch (ofBatch line19_2938) (stitch (ofBatch line19_2941) (ofBatch line19_2944))) (stitch (ofBatch line19_2947) (stitch (ofBatch line19_2950) (ofBatch line19_2953)))))

#print axioms SunPack.check19_75
end SunPack
