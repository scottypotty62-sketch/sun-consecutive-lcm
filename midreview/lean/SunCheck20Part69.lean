import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2960 : batch thin20 2960 4 = true := by decide +kernel
private theorem line20_2964 : batch thin20 2964 4 = true := by decide +kernel
private theorem line20_2968 : batch thin20 2968 4 = true := by decide +kernel
private theorem line20_2972 : batch thin20 2972 4 = true := by decide +kernel
private theorem line20_2976 : batch thin20 2976 4 = true := by decide +kernel
private theorem line20_2980 : batch thin20 2980 4 = true := by decide +kernel
private theorem line20_2984 : batch thin20 2984 4 = true := by decide +kernel
private theorem line20_2988 : batch thin20 2988 4 = true := by decide +kernel
private theorem line20_2992 : batch thin20 2992 4 = true := by decide +kernel
private theorem line20_2996 : batch thin20 2996 4 = true := by decide +kernel

theorem check20_69 : RangeOK thin20 2960 3000 :=
  (stitch (stitch (stitch (ofBatch line20_2960) (ofBatch line20_2964)) (stitch (ofBatch line20_2968) (stitch (ofBatch line20_2972) (ofBatch line20_2976)))) (stitch (stitch (ofBatch line20_2980) (ofBatch line20_2984)) (stitch (ofBatch line20_2988) (stitch (ofBatch line20_2992) (ofBatch line20_2996)))))

#print axioms SunPack.check20_69
end SunPack
