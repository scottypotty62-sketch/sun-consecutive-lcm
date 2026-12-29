import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_976 : batch plan17 976 4 = true := by decide +kernel
private theorem line17_980 : batch plan17 980 4 = true := by decide +kernel
private theorem line17_984 : batch plan17 984 4 = true := by decide +kernel
private theorem line17_988 : batch plan17 988 4 = true := by decide +kernel
private theorem line17_992 : batch plan17 992 4 = true := by decide +kernel
private theorem line17_996 : batch plan17 996 4 = true := by decide +kernel
private theorem line17_1000 : batch plan17 1000 4 = true := by decide +kernel
private theorem line17_1004 : batch plan17 1004 4 = true := by decide +kernel
private theorem line17_1008 : batch plan17 1008 4 = true := by decide +kernel
private theorem line17_1012 : batch plan17 1012 4 = true := by decide +kernel
private theorem line17_1016 : batch plan17 1016 4 = true := by decide +kernel
private theorem line17_1020 : batch plan17 1020 4 = true := by decide +kernel

theorem check17_16 : RangeOK plan17 976 1024 :=
  (stitch (stitch (stitch (ofBatch line17_976) (stitch (ofBatch line17_980) (ofBatch line17_984))) (stitch (ofBatch line17_988) (stitch (ofBatch line17_992) (ofBatch line17_996)))) (stitch (stitch (ofBatch line17_1000) (stitch (ofBatch line17_1004) (ofBatch line17_1008))) (stitch (ofBatch line17_1012) (stitch (ofBatch line17_1016) (ofBatch line17_1020)))))

#print axioms SunPack.check17_16
end SunPack
