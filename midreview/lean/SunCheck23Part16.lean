import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_976 : batch plan23 976 4 = true := by decide +kernel
private theorem line23_980 : batch plan23 980 4 = true := by decide +kernel
private theorem line23_984 : batch plan23 984 4 = true := by decide +kernel
private theorem line23_988 : batch plan23 988 4 = true := by decide +kernel
private theorem line23_992 : batch plan23 992 4 = true := by decide +kernel
private theorem line23_996 : batch plan23 996 4 = true := by decide +kernel
private theorem line23_1000 : batch plan23 1000 4 = true := by decide +kernel
private theorem line23_1004 : batch plan23 1004 4 = true := by decide +kernel
private theorem line23_1008 : batch plan23 1008 4 = true := by decide +kernel
private theorem line23_1012 : batch plan23 1012 4 = true := by decide +kernel
private theorem line23_1016 : batch plan23 1016 4 = true := by decide +kernel
private theorem line23_1020 : batch plan23 1020 4 = true := by decide +kernel

theorem check23_16 : RangeOK plan23 976 1024 :=
  (stitch (stitch (stitch (ofBatch line23_976) (stitch (ofBatch line23_980) (ofBatch line23_984))) (stitch (ofBatch line23_988) (stitch (ofBatch line23_992) (ofBatch line23_996)))) (stitch (stitch (ofBatch line23_1000) (stitch (ofBatch line23_1004) (ofBatch line23_1008))) (stitch (ofBatch line23_1012) (stitch (ofBatch line23_1016) (ofBatch line23_1020)))))

#print axioms SunPack.check23_16
end SunPack
