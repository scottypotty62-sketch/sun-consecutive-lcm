import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3960 : batch thin20 3960 4 = true := by decide +kernel
private theorem line20_3964 : batch thin20 3964 4 = true := by decide +kernel
private theorem line20_3968 : batch thin20 3968 4 = true := by decide +kernel
private theorem line20_3972 : batch thin20 3972 4 = true := by decide +kernel
private theorem line20_3976 : batch thin20 3976 4 = true := by decide +kernel
private theorem line20_3980 : batch thin20 3980 4 = true := by decide +kernel
private theorem line20_3984 : batch thin20 3984 4 = true := by decide +kernel
private theorem line20_3988 : batch thin20 3988 4 = true := by decide +kernel
private theorem line20_3992 : batch thin20 3992 4 = true := by decide +kernel
private theorem line20_3996 : batch thin20 3996 4 = true := by decide +kernel

theorem check20_94 : RangeOK thin20 3960 4000 :=
  (stitch (stitch (stitch (ofBatch line20_3960) (ofBatch line20_3964)) (stitch (ofBatch line20_3968) (stitch (ofBatch line20_3972) (ofBatch line20_3976)))) (stitch (stitch (ofBatch line20_3980) (ofBatch line20_3984)) (stitch (ofBatch line20_3988) (stitch (ofBatch line20_3992) (ofBatch line20_3996)))))

#print axioms SunPack.check20_94
end SunPack
