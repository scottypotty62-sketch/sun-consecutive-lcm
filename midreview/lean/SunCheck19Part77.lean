import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2992 : batch plan19 2992 3 = true := by decide +kernel
private theorem line19_2995 : batch plan19 2995 3 = true := by decide +kernel
private theorem line19_2998 : batch plan19 2998 3 = true := by decide +kernel
private theorem line19_3001 : batch plan19 3001 3 = true := by decide +kernel
private theorem line19_3004 : batch plan19 3004 3 = true := by decide +kernel
private theorem line19_3007 : batch plan19 3007 3 = true := by decide +kernel
private theorem line19_3010 : batch plan19 3010 3 = true := by decide +kernel
private theorem line19_3013 : batch plan19 3013 3 = true := by decide +kernel
private theorem line19_3016 : batch plan19 3016 3 = true := by decide +kernel
private theorem line19_3019 : batch plan19 3019 3 = true := by decide +kernel
private theorem line19_3022 : batch plan19 3022 3 = true := by decide +kernel
private theorem line19_3025 : batch plan19 3025 3 = true := by decide +kernel

theorem check19_77 : RangeOK plan19 2992 3028 :=
  (stitch (stitch (stitch (ofBatch line19_2992) (stitch (ofBatch line19_2995) (ofBatch line19_2998))) (stitch (ofBatch line19_3001) (stitch (ofBatch line19_3004) (ofBatch line19_3007)))) (stitch (stitch (ofBatch line19_3010) (stitch (ofBatch line19_3013) (ofBatch line19_3016))) (stitch (ofBatch line19_3019) (stitch (ofBatch line19_3022) (ofBatch line19_3025)))))

#print axioms SunPack.check19_77
end SunPack
