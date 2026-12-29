import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_976 : batch plan19 976 3 = true := by decide +kernel
private theorem line19_979 : batch plan19 979 3 = true := by decide +kernel
private theorem line19_982 : batch plan19 982 3 = true := by decide +kernel
private theorem line19_985 : batch plan19 985 3 = true := by decide +kernel
private theorem line19_988 : batch plan19 988 3 = true := by decide +kernel
private theorem line19_991 : batch plan19 991 3 = true := by decide +kernel
private theorem line19_994 : batch plan19 994 3 = true := by decide +kernel
private theorem line19_997 : batch plan19 997 3 = true := by decide +kernel
private theorem line19_1000 : batch plan19 1000 3 = true := by decide +kernel
private theorem line19_1003 : batch plan19 1003 3 = true := by decide +kernel
private theorem line19_1006 : batch plan19 1006 3 = true := by decide +kernel
private theorem line19_1009 : batch plan19 1009 3 = true := by decide +kernel

theorem check19_21 : RangeOK plan19 976 1012 :=
  (stitch (stitch (stitch (ofBatch line19_976) (stitch (ofBatch line19_979) (ofBatch line19_982))) (stitch (ofBatch line19_985) (stitch (ofBatch line19_988) (ofBatch line19_991)))) (stitch (stitch (ofBatch line19_994) (stitch (ofBatch line19_997) (ofBatch line19_1000))) (stitch (ofBatch line19_1003) (stitch (ofBatch line19_1006) (ofBatch line19_1009)))))

#print axioms SunPack.check19_21
end SunPack
