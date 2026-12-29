import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_928 : batch plan23 928 4 = true := by decide +kernel
private theorem line23_932 : batch plan23 932 4 = true := by decide +kernel
private theorem line23_936 : batch plan23 936 4 = true := by decide +kernel
private theorem line23_940 : batch plan23 940 4 = true := by decide +kernel
private theorem line23_944 : batch plan23 944 4 = true := by decide +kernel
private theorem line23_948 : batch plan23 948 4 = true := by decide +kernel
private theorem line23_952 : batch plan23 952 4 = true := by decide +kernel
private theorem line23_956 : batch plan23 956 4 = true := by decide +kernel
private theorem line23_960 : batch plan23 960 4 = true := by decide +kernel
private theorem line23_964 : batch plan23 964 4 = true := by decide +kernel
private theorem line23_968 : batch plan23 968 4 = true := by decide +kernel
private theorem line23_972 : batch plan23 972 4 = true := by decide +kernel

theorem check23_15 : RangeOK plan23 928 976 :=
  (stitch (stitch (stitch (ofBatch line23_928) (stitch (ofBatch line23_932) (ofBatch line23_936))) (stitch (ofBatch line23_940) (stitch (ofBatch line23_944) (ofBatch line23_948)))) (stitch (stitch (ofBatch line23_952) (stitch (ofBatch line23_956) (ofBatch line23_960))) (stitch (ofBatch line23_964) (stitch (ofBatch line23_968) (ofBatch line23_972)))))

#print axioms SunPack.check23_15
end SunPack
