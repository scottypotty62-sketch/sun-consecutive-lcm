import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1360 : batch plan18 1360 4 = true := by decide +kernel
private theorem line18_1364 : batch plan18 1364 4 = true := by decide +kernel
private theorem line18_1368 : batch plan18 1368 4 = true := by decide +kernel
private theorem line18_1372 : batch plan18 1372 4 = true := by decide +kernel
private theorem line18_1376 : batch plan18 1376 4 = true := by decide +kernel
private theorem line18_1380 : batch plan18 1380 4 = true := by decide +kernel
private theorem line18_1384 : batch plan18 1384 4 = true := by decide +kernel
private theorem line18_1388 : batch plan18 1388 4 = true := by decide +kernel
private theorem line18_1392 : batch plan18 1392 4 = true := by decide +kernel
private theorem line18_1396 : batch plan18 1396 4 = true := by decide +kernel
private theorem line18_1400 : batch plan18 1400 4 = true := by decide +kernel
private theorem line18_1404 : batch plan18 1404 4 = true := by decide +kernel

theorem check18_24 : RangeOK plan18 1360 1408 :=
  (stitch (stitch (stitch (ofBatch line18_1360) (stitch (ofBatch line18_1364) (ofBatch line18_1368))) (stitch (ofBatch line18_1372) (stitch (ofBatch line18_1376) (ofBatch line18_1380)))) (stitch (stitch (ofBatch line18_1384) (stitch (ofBatch line18_1388) (ofBatch line18_1392))) (stitch (ofBatch line18_1396) (stitch (ofBatch line18_1400) (ofBatch line18_1404)))))

#print axioms SunPack.check18_24
end SunPack
