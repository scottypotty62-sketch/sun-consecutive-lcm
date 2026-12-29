import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1360 : batch plan17 1360 4 = true := by decide +kernel
private theorem line17_1364 : batch plan17 1364 4 = true := by decide +kernel
private theorem line17_1368 : batch plan17 1368 4 = true := by decide +kernel
private theorem line17_1372 : batch plan17 1372 4 = true := by decide +kernel
private theorem line17_1376 : batch plan17 1376 4 = true := by decide +kernel
private theorem line17_1380 : batch plan17 1380 4 = true := by decide +kernel
private theorem line17_1384 : batch plan17 1384 4 = true := by decide +kernel
private theorem line17_1388 : batch plan17 1388 4 = true := by decide +kernel
private theorem line17_1392 : batch plan17 1392 4 = true := by decide +kernel
private theorem line17_1396 : batch plan17 1396 4 = true := by decide +kernel
private theorem line17_1400 : batch plan17 1400 4 = true := by decide +kernel
private theorem line17_1404 : batch plan17 1404 4 = true := by decide +kernel

theorem check17_24 : RangeOK plan17 1360 1408 :=
  (stitch (stitch (stitch (ofBatch line17_1360) (stitch (ofBatch line17_1364) (ofBatch line17_1368))) (stitch (ofBatch line17_1372) (stitch (ofBatch line17_1376) (ofBatch line17_1380)))) (stitch (stitch (ofBatch line17_1384) (stitch (ofBatch line17_1388) (ofBatch line17_1392))) (stitch (ofBatch line17_1396) (stitch (ofBatch line17_1400) (ofBatch line17_1404)))))

#print axioms SunPack.check17_24
end SunPack
