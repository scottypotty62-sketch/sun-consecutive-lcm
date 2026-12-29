import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_904 : batch plan19 904 3 = true := by decide +kernel
private theorem line19_907 : batch plan19 907 3 = true := by decide +kernel
private theorem line19_910 : batch plan19 910 3 = true := by decide +kernel
private theorem line19_913 : batch plan19 913 3 = true := by decide +kernel
private theorem line19_916 : batch plan19 916 3 = true := by decide +kernel
private theorem line19_919 : batch plan19 919 3 = true := by decide +kernel
private theorem line19_922 : batch plan19 922 3 = true := by decide +kernel
private theorem line19_925 : batch plan19 925 3 = true := by decide +kernel
private theorem line19_928 : batch plan19 928 3 = true := by decide +kernel
private theorem line19_931 : batch plan19 931 3 = true := by decide +kernel
private theorem line19_934 : batch plan19 934 3 = true := by decide +kernel
private theorem line19_937 : batch plan19 937 3 = true := by decide +kernel

theorem check19_19 : RangeOK plan19 904 940 :=
  (stitch (stitch (stitch (ofBatch line19_904) (stitch (ofBatch line19_907) (ofBatch line19_910))) (stitch (ofBatch line19_913) (stitch (ofBatch line19_916) (ofBatch line19_919)))) (stitch (stitch (ofBatch line19_922) (stitch (ofBatch line19_925) (ofBatch line19_928))) (stitch (ofBatch line19_931) (stitch (ofBatch line19_934) (ofBatch line19_937)))))

#print axioms SunPack.check19_19
end SunPack
