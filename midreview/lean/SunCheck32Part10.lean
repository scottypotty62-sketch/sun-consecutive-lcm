import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_944 : batch plan32 944 4 = true := by decide +kernel
private theorem line32_948 : batch plan32 948 4 = true := by decide +kernel
private theorem line32_952 : batch plan32 952 4 = true := by decide +kernel
private theorem line32_956 : batch plan32 956 4 = true := by decide +kernel
private theorem line32_960 : batch plan32 960 4 = true := by decide +kernel
private theorem line32_964 : batch plan32 964 4 = true := by decide +kernel
private theorem line32_968 : batch plan32 968 4 = true := by decide +kernel
private theorem line32_972 : batch plan32 972 4 = true := by decide +kernel
private theorem line32_976 : batch plan32 976 4 = true := by decide +kernel
private theorem line32_980 : batch plan32 980 4 = true := by decide +kernel
private theorem line32_984 : batch plan32 984 4 = true := by decide +kernel
private theorem line32_988 : batch plan32 988 4 = true := by decide +kernel

theorem check32_10 : RangeOK plan32 944 992 :=
  (stitch (stitch (stitch (ofBatch line32_944) (stitch (ofBatch line32_948) (ofBatch line32_952))) (stitch (ofBatch line32_956) (stitch (ofBatch line32_960) (ofBatch line32_964)))) (stitch (stitch (ofBatch line32_968) (stitch (ofBatch line32_972) (ofBatch line32_976))) (stitch (ofBatch line32_980) (stitch (ofBatch line32_984) (ofBatch line32_988)))))

#print axioms SunPack.check32_10
end SunPack
