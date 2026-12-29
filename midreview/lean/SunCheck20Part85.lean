import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3600 : batch thin20 3600 4 = true := by decide +kernel
private theorem line20_3604 : batch thin20 3604 4 = true := by decide +kernel
private theorem line20_3608 : batch thin20 3608 4 = true := by decide +kernel
private theorem line20_3612 : batch thin20 3612 4 = true := by decide +kernel
private theorem line20_3616 : batch thin20 3616 4 = true := by decide +kernel
private theorem line20_3620 : batch thin20 3620 4 = true := by decide +kernel
private theorem line20_3624 : batch thin20 3624 4 = true := by decide +kernel
private theorem line20_3628 : batch thin20 3628 4 = true := by decide +kernel
private theorem line20_3632 : batch thin20 3632 4 = true := by decide +kernel
private theorem line20_3636 : batch thin20 3636 4 = true := by decide +kernel

theorem check20_85 : RangeOK thin20 3600 3640 :=
  (stitch (stitch (stitch (ofBatch line20_3600) (ofBatch line20_3604)) (stitch (ofBatch line20_3608) (stitch (ofBatch line20_3612) (ofBatch line20_3616)))) (stitch (stitch (ofBatch line20_3620) (ofBatch line20_3624)) (stitch (ofBatch line20_3628) (stitch (ofBatch line20_3632) (ofBatch line20_3636)))))

#print axioms SunPack.check20_85
end SunPack
