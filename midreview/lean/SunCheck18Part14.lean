import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_880 : batch plan18 880 4 = true := by decide +kernel
private theorem line18_884 : batch plan18 884 4 = true := by decide +kernel
private theorem line18_888 : batch plan18 888 4 = true := by decide +kernel
private theorem line18_892 : batch plan18 892 4 = true := by decide +kernel
private theorem line18_896 : batch plan18 896 4 = true := by decide +kernel
private theorem line18_900 : batch plan18 900 4 = true := by decide +kernel
private theorem line18_904 : batch plan18 904 4 = true := by decide +kernel
private theorem line18_908 : batch plan18 908 4 = true := by decide +kernel
private theorem line18_912 : batch plan18 912 4 = true := by decide +kernel
private theorem line18_916 : batch plan18 916 4 = true := by decide +kernel
private theorem line18_920 : batch plan18 920 4 = true := by decide +kernel
private theorem line18_924 : batch plan18 924 4 = true := by decide +kernel

theorem check18_14 : RangeOK plan18 880 928 :=
  (stitch (stitch (stitch (ofBatch line18_880) (stitch (ofBatch line18_884) (ofBatch line18_888))) (stitch (ofBatch line18_892) (stitch (ofBatch line18_896) (ofBatch line18_900)))) (stitch (stitch (ofBatch line18_904) (stitch (ofBatch line18_908) (ofBatch line18_912))) (stitch (ofBatch line18_916) (stitch (ofBatch line18_920) (ofBatch line18_924)))))

#print axioms SunPack.check18_14
end SunPack
