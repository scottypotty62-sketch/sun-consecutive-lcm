import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1360 : batch plan23 1360 4 = true := by decide +kernel
private theorem line23_1364 : batch plan23 1364 4 = true := by decide +kernel
private theorem line23_1368 : batch plan23 1368 4 = true := by decide +kernel
private theorem line23_1372 : batch plan23 1372 4 = true := by decide +kernel
private theorem line23_1376 : batch plan23 1376 4 = true := by decide +kernel
private theorem line23_1380 : batch plan23 1380 4 = true := by decide +kernel
private theorem line23_1384 : batch plan23 1384 4 = true := by decide +kernel
private theorem line23_1388 : batch plan23 1388 4 = true := by decide +kernel
private theorem line23_1392 : batch plan23 1392 4 = true := by decide +kernel
private theorem line23_1396 : batch plan23 1396 4 = true := by decide +kernel
private theorem line23_1400 : batch plan23 1400 4 = true := by decide +kernel
private theorem line23_1404 : batch plan23 1404 4 = true := by decide +kernel

theorem check23_24 : RangeOK plan23 1360 1408 :=
  (stitch (stitch (stitch (ofBatch line23_1360) (stitch (ofBatch line23_1364) (ofBatch line23_1368))) (stitch (ofBatch line23_1372) (stitch (ofBatch line23_1376) (ofBatch line23_1380)))) (stitch (stitch (ofBatch line23_1384) (stitch (ofBatch line23_1388) (ofBatch line23_1392))) (stitch (ofBatch line23_1396) (stitch (ofBatch line23_1400) (ofBatch line23_1404)))))

#print axioms SunPack.check23_24
end SunPack
