import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_880 : batch plan17 880 4 = true := by decide +kernel
private theorem line17_884 : batch plan17 884 4 = true := by decide +kernel
private theorem line17_888 : batch plan17 888 4 = true := by decide +kernel
private theorem line17_892 : batch plan17 892 4 = true := by decide +kernel
private theorem line17_896 : batch plan17 896 4 = true := by decide +kernel
private theorem line17_900 : batch plan17 900 4 = true := by decide +kernel
private theorem line17_904 : batch plan17 904 4 = true := by decide +kernel
private theorem line17_908 : batch plan17 908 4 = true := by decide +kernel
private theorem line17_912 : batch plan17 912 4 = true := by decide +kernel
private theorem line17_916 : batch plan17 916 4 = true := by decide +kernel
private theorem line17_920 : batch plan17 920 4 = true := by decide +kernel
private theorem line17_924 : batch plan17 924 4 = true := by decide +kernel

theorem check17_14 : RangeOK plan17 880 928 :=
  (stitch (stitch (stitch (ofBatch line17_880) (stitch (ofBatch line17_884) (ofBatch line17_888))) (stitch (ofBatch line17_892) (stitch (ofBatch line17_896) (ofBatch line17_900)))) (stitch (stitch (ofBatch line17_904) (stitch (ofBatch line17_908) (ofBatch line17_912))) (stitch (ofBatch line17_916) (stitch (ofBatch line17_920) (ofBatch line17_924)))))

#print axioms SunPack.check17_14
end SunPack
