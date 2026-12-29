import SunMasks17
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17_928 : batch plan17 928 4 = true := by decide +kernel
private theorem line17_932 : batch plan17 932 4 = true := by decide +kernel
private theorem line17_936 : batch plan17 936 4 = true := by decide +kernel
private theorem line17_940 : batch plan17 940 4 = true := by decide +kernel
private theorem line17_944 : batch plan17 944 4 = true := by decide +kernel
private theorem line17_948 : batch plan17 948 4 = true := by decide +kernel
private theorem line17_952 : batch plan17 952 4 = true := by decide +kernel
private theorem line17_956 : batch plan17 956 4 = true := by decide +kernel
private theorem line17_960 : batch plan17 960 4 = true := by decide +kernel
private theorem line17_964 : batch plan17 964 4 = true := by decide +kernel
private theorem line17_968 : batch plan17 968 4 = true := by decide +kernel
private theorem line17_972 : batch plan17 972 4 = true := by decide +kernel

theorem check17_15 : RangeOK plan17 928 976 :=
  (stitch (stitch (stitch (ofBatch line17_928) (stitch (ofBatch line17_932) (ofBatch line17_936))) (stitch (ofBatch line17_940) (stitch (ofBatch line17_944) (ofBatch line17_948)))) (stitch (stitch (ofBatch line17_952) (stitch (ofBatch line17_956) (ofBatch line17_960))) (stitch (ofBatch line17_964) (stitch (ofBatch line17_968) (ofBatch line17_972)))))

#print axioms SunPack.check17_15
end SunPack
