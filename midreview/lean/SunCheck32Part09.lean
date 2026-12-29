import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_896 : batch plan32 896 4 = true := by decide +kernel
private theorem line32_900 : batch plan32 900 4 = true := by decide +kernel
private theorem line32_904 : batch plan32 904 4 = true := by decide +kernel
private theorem line32_908 : batch plan32 908 4 = true := by decide +kernel
private theorem line32_912 : batch plan32 912 4 = true := by decide +kernel
private theorem line32_916 : batch plan32 916 4 = true := by decide +kernel
private theorem line32_920 : batch plan32 920 4 = true := by decide +kernel
private theorem line32_924 : batch plan32 924 4 = true := by decide +kernel
private theorem line32_928 : batch plan32 928 4 = true := by decide +kernel
private theorem line32_932 : batch plan32 932 4 = true := by decide +kernel
private theorem line32_936 : batch plan32 936 4 = true := by decide +kernel
private theorem line32_940 : batch plan32 940 4 = true := by decide +kernel

theorem check32_9 : RangeOK plan32 896 944 :=
  (stitch (stitch (stitch (ofBatch line32_896) (stitch (ofBatch line32_900) (ofBatch line32_904))) (stitch (ofBatch line32_908) (stitch (ofBatch line32_912) (ofBatch line32_916)))) (stitch (stitch (ofBatch line32_920) (stitch (ofBatch line32_924) (ofBatch line32_928))) (stitch (ofBatch line32_932) (stitch (ofBatch line32_936) (ofBatch line32_940)))))

#print axioms SunPack.check32_9
end SunPack
