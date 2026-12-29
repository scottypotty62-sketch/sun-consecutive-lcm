import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1336 : batch plan19 1336 3 = true := by decide +kernel
private theorem line19_1339 : batch plan19 1339 3 = true := by decide +kernel
private theorem line19_1342 : batch plan19 1342 3 = true := by decide +kernel
private theorem line19_1345 : batch plan19 1345 3 = true := by decide +kernel
private theorem line19_1348 : batch plan19 1348 3 = true := by decide +kernel
private theorem line19_1351 : batch plan19 1351 3 = true := by decide +kernel
private theorem line19_1354 : batch plan19 1354 3 = true := by decide +kernel
private theorem line19_1357 : batch plan19 1357 3 = true := by decide +kernel
private theorem line19_1360 : batch plan19 1360 3 = true := by decide +kernel
private theorem line19_1363 : batch plan19 1363 3 = true := by decide +kernel
private theorem line19_1366 : batch plan19 1366 3 = true := by decide +kernel
private theorem line19_1369 : batch plan19 1369 3 = true := by decide +kernel

theorem check19_31 : RangeOK plan19 1336 1372 :=
  (stitch (stitch (stitch (ofBatch line19_1336) (stitch (ofBatch line19_1339) (ofBatch line19_1342))) (stitch (ofBatch line19_1345) (stitch (ofBatch line19_1348) (ofBatch line19_1351)))) (stitch (stitch (ofBatch line19_1354) (stitch (ofBatch line19_1357) (ofBatch line19_1360))) (stitch (ofBatch line19_1363) (stitch (ofBatch line19_1366) (ofBatch line19_1369)))))

#print axioms SunPack.check19_31
end SunPack
