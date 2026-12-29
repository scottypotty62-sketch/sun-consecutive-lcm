import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_1504 : batch plan23 1504 4 = true := by decide +kernel
private theorem line23_1508 : batch plan23 1508 4 = true := by decide +kernel
private theorem line23_1512 : batch plan23 1512 4 = true := by decide +kernel
private theorem line23_1516 : batch plan23 1516 4 = true := by decide +kernel
private theorem line23_1520 : batch plan23 1520 4 = true := by decide +kernel
private theorem line23_1524 : batch plan23 1524 4 = true := by decide +kernel
private theorem line23_1528 : batch plan23 1528 4 = true := by decide +kernel
private theorem line23_1532 : batch plan23 1532 4 = true := by decide +kernel
private theorem line23_1536 : batch plan23 1536 4 = true := by decide +kernel
private theorem line23_1540 : batch plan23 1540 4 = true := by decide +kernel
private theorem line23_1544 : batch plan23 1544 4 = true := by decide +kernel
private theorem line23_1548 : batch plan23 1548 4 = true := by decide +kernel

theorem check23_27 : RangeOK plan23 1504 1552 :=
  (stitch (stitch (stitch (ofBatch line23_1504) (stitch (ofBatch line23_1508) (ofBatch line23_1512))) (stitch (ofBatch line23_1516) (stitch (ofBatch line23_1520) (ofBatch line23_1524)))) (stitch (stitch (ofBatch line23_1528) (stitch (ofBatch line23_1532) (ofBatch line23_1536))) (stitch (ofBatch line23_1540) (stitch (ofBatch line23_1544) (ofBatch line23_1548)))))

#print axioms SunPack.check23_27
end SunPack
