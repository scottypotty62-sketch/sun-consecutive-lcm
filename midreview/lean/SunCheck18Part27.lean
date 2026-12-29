import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_1504 : batch plan18 1504 4 = true := by decide +kernel
private theorem line18_1508 : batch plan18 1508 4 = true := by decide +kernel
private theorem line18_1512 : batch plan18 1512 4 = true := by decide +kernel
private theorem line18_1516 : batch plan18 1516 4 = true := by decide +kernel
private theorem line18_1520 : batch plan18 1520 4 = true := by decide +kernel
private theorem line18_1524 : batch plan18 1524 4 = true := by decide +kernel
private theorem line18_1528 : batch plan18 1528 4 = true := by decide +kernel
private theorem line18_1532 : batch plan18 1532 4 = true := by decide +kernel
private theorem line18_1536 : batch plan18 1536 4 = true := by decide +kernel
private theorem line18_1540 : batch plan18 1540 4 = true := by decide +kernel
private theorem line18_1544 : batch plan18 1544 4 = true := by decide +kernel
private theorem line18_1548 : batch plan18 1548 4 = true := by decide +kernel

theorem check18_27 : RangeOK plan18 1504 1552 :=
  (stitch (stitch (stitch (ofBatch line18_1504) (stitch (ofBatch line18_1508) (ofBatch line18_1512))) (stitch (ofBatch line18_1516) (stitch (ofBatch line18_1520) (ofBatch line18_1524)))) (stitch (stitch (ofBatch line18_1528) (stitch (ofBatch line18_1532) (ofBatch line18_1536))) (stitch (ofBatch line18_1540) (stitch (ofBatch line18_1544) (ofBatch line18_1548)))))

#print axioms SunPack.check18_27
end SunPack
