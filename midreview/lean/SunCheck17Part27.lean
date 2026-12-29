import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_1504 : batch plan17 1504 4 = true := by decide +kernel
private theorem line17_1508 : batch plan17 1508 4 = true := by decide +kernel
private theorem line17_1512 : batch plan17 1512 4 = true := by decide +kernel
private theorem line17_1516 : batch plan17 1516 4 = true := by decide +kernel
private theorem line17_1520 : batch plan17 1520 4 = true := by decide +kernel
private theorem line17_1524 : batch plan17 1524 4 = true := by decide +kernel
private theorem line17_1528 : batch plan17 1528 4 = true := by decide +kernel
private theorem line17_1532 : batch plan17 1532 4 = true := by decide +kernel
private theorem line17_1536 : batch plan17 1536 4 = true := by decide +kernel
private theorem line17_1540 : batch plan17 1540 4 = true := by decide +kernel
private theorem line17_1544 : batch plan17 1544 4 = true := by decide +kernel
private theorem line17_1548 : batch plan17 1548 4 = true := by decide +kernel

theorem check17_27 : RangeOK plan17 1504 1552 :=
  (stitch (stitch (stitch (ofBatch line17_1504) (stitch (ofBatch line17_1508) (ofBatch line17_1512))) (stitch (ofBatch line17_1516) (stitch (ofBatch line17_1520) (ofBatch line17_1524)))) (stitch (stitch (ofBatch line17_1528) (stitch (ofBatch line17_1532) (ofBatch line17_1536))) (stitch (ofBatch line17_1540) (stitch (ofBatch line17_1544) (ofBatch line17_1548)))))

#print axioms SunPack.check17_27
end SunPack
