import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_940 : batch plan19 940 3 = true := by decide +kernel
private theorem line19_943 : batch plan19 943 3 = true := by decide +kernel
private theorem line19_946 : batch plan19 946 3 = true := by decide +kernel
private theorem line19_949 : batch plan19 949 3 = true := by decide +kernel
private theorem line19_952 : batch plan19 952 3 = true := by decide +kernel
private theorem line19_955 : batch plan19 955 3 = true := by decide +kernel
private theorem line19_958 : batch plan19 958 3 = true := by decide +kernel
private theorem line19_961 : batch plan19 961 3 = true := by decide +kernel
private theorem line19_964 : batch plan19 964 3 = true := by decide +kernel
private theorem line19_967 : batch plan19 967 3 = true := by decide +kernel
private theorem line19_970 : batch plan19 970 3 = true := by decide +kernel
private theorem line19_973 : batch plan19 973 3 = true := by decide +kernel

theorem check19_20 : RangeOK plan19 940 976 :=
  (stitch (stitch (stitch (ofBatch line19_940) (stitch (ofBatch line19_943) (ofBatch line19_946))) (stitch (ofBatch line19_949) (stitch (ofBatch line19_952) (ofBatch line19_955)))) (stitch (stitch (ofBatch line19_958) (stitch (ofBatch line19_961) (ofBatch line19_964))) (stitch (ofBatch line19_967) (stitch (ofBatch line19_970) (ofBatch line19_973)))))

#print axioms SunPack.check19_20
end SunPack
