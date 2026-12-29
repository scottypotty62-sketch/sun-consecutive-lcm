import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_976 : batch plan18 976 4 = true := by decide +kernel
private theorem line18_980 : batch plan18 980 4 = true := by decide +kernel
private theorem line18_984 : batch plan18 984 4 = true := by decide +kernel
private theorem line18_988 : batch plan18 988 4 = true := by decide +kernel
private theorem line18_992 : batch plan18 992 4 = true := by decide +kernel
private theorem line18_996 : batch plan18 996 4 = true := by decide +kernel
private theorem line18_1000 : batch plan18 1000 4 = true := by decide +kernel
private theorem line18_1004 : batch plan18 1004 4 = true := by decide +kernel
private theorem line18_1008 : batch plan18 1008 4 = true := by decide +kernel
private theorem line18_1012 : batch plan18 1012 4 = true := by decide +kernel
private theorem line18_1016 : batch plan18 1016 4 = true := by decide +kernel
private theorem line18_1020 : batch plan18 1020 4 = true := by decide +kernel

theorem check18_16 : RangeOK plan18 976 1024 :=
  (stitch (stitch (stitch (ofBatch line18_976) (stitch (ofBatch line18_980) (ofBatch line18_984))) (stitch (ofBatch line18_988) (stitch (ofBatch line18_992) (ofBatch line18_996)))) (stitch (stitch (ofBatch line18_1000) (stitch (ofBatch line18_1004) (ofBatch line18_1008))) (stitch (ofBatch line18_1012) (stitch (ofBatch line18_1016) (ofBatch line18_1020)))))

#print axioms SunPack.check18_16
end SunPack
