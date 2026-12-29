import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2956 : batch plan19 2956 3 = true := by decide +kernel
private theorem line19_2959 : batch plan19 2959 3 = true := by decide +kernel
private theorem line19_2962 : batch plan19 2962 3 = true := by decide +kernel
private theorem line19_2965 : batch plan19 2965 3 = true := by decide +kernel
private theorem line19_2968 : batch plan19 2968 3 = true := by decide +kernel
private theorem line19_2971 : batch plan19 2971 3 = true := by decide +kernel
private theorem line19_2974 : batch plan19 2974 3 = true := by decide +kernel
private theorem line19_2977 : batch plan19 2977 3 = true := by decide +kernel
private theorem line19_2980 : batch plan19 2980 3 = true := by decide +kernel
private theorem line19_2983 : batch plan19 2983 3 = true := by decide +kernel
private theorem line19_2986 : batch plan19 2986 3 = true := by decide +kernel
private theorem line19_2989 : batch plan19 2989 3 = true := by decide +kernel

theorem check19_76 : RangeOK plan19 2956 2992 :=
  (stitch (stitch (stitch (ofBatch line19_2956) (stitch (ofBatch line19_2959) (ofBatch line19_2962))) (stitch (ofBatch line19_2965) (stitch (ofBatch line19_2968) (ofBatch line19_2971)))) (stitch (stitch (ofBatch line19_2974) (stitch (ofBatch line19_2977) (ofBatch line19_2980))) (stitch (ofBatch line19_2983) (stitch (ofBatch line19_2986) (ofBatch line19_2989)))))

#print axioms SunPack.check19_76
end SunPack
