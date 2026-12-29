import SunMasks18
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line18_928 : batch plan18 928 4 = true := by decide +kernel
private theorem line18_932 : batch plan18 932 4 = true := by decide +kernel
private theorem line18_936 : batch plan18 936 4 = true := by decide +kernel
private theorem line18_940 : batch plan18 940 4 = true := by decide +kernel
private theorem line18_944 : batch plan18 944 4 = true := by decide +kernel
private theorem line18_948 : batch plan18 948 4 = true := by decide +kernel
private theorem line18_952 : batch plan18 952 4 = true := by decide +kernel
private theorem line18_956 : batch plan18 956 4 = true := by decide +kernel
private theorem line18_960 : batch plan18 960 4 = true := by decide +kernel
private theorem line18_964 : batch plan18 964 4 = true := by decide +kernel
private theorem line18_968 : batch plan18 968 4 = true := by decide +kernel
private theorem line18_972 : batch plan18 972 4 = true := by decide +kernel

theorem check18_15 : RangeOK plan18 928 976 :=
  (stitch (stitch (stitch (ofBatch line18_928) (stitch (ofBatch line18_932) (ofBatch line18_936))) (stitch (ofBatch line18_940) (stitch (ofBatch line18_944) (ofBatch line18_948)))) (stitch (stitch (ofBatch line18_952) (stitch (ofBatch line18_956) (ofBatch line18_960))) (stitch (ofBatch line18_964) (stitch (ofBatch line18_968) (ofBatch line18_972)))))

#print axioms SunPack.check18_15
end SunPack
