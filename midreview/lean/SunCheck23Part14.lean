import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_880 : batch plan23 880 4 = true := by decide +kernel
private theorem line23_884 : batch plan23 884 4 = true := by decide +kernel
private theorem line23_888 : batch plan23 888 4 = true := by decide +kernel
private theorem line23_892 : batch plan23 892 4 = true := by decide +kernel
private theorem line23_896 : batch plan23 896 4 = true := by decide +kernel
private theorem line23_900 : batch plan23 900 4 = true := by decide +kernel
private theorem line23_904 : batch plan23 904 4 = true := by decide +kernel
private theorem line23_908 : batch plan23 908 4 = true := by decide +kernel
private theorem line23_912 : batch plan23 912 4 = true := by decide +kernel
private theorem line23_916 : batch plan23 916 4 = true := by decide +kernel
private theorem line23_920 : batch plan23 920 4 = true := by decide +kernel
private theorem line23_924 : batch plan23 924 4 = true := by decide +kernel

theorem check23_14 : RangeOK plan23 880 928 :=
  (stitch (stitch (stitch (ofBatch line23_880) (stitch (ofBatch line23_884) (ofBatch line23_888))) (stitch (ofBatch line23_892) (stitch (ofBatch line23_896) (ofBatch line23_900)))) (stitch (stitch (ofBatch line23_904) (stitch (ofBatch line23_908) (ofBatch line23_912))) (stitch (ofBatch line23_916) (stitch (ofBatch line23_920) (ofBatch line23_924)))))

#print axioms SunPack.check23_14
end SunPack
