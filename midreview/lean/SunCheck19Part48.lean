import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1948 : batch plan19 1948 3 = true := by decide +kernel
private theorem line19_1951 : batch plan19 1951 3 = true := by decide +kernel
private theorem line19_1954 : batch plan19 1954 3 = true := by decide +kernel
private theorem line19_1957 : batch plan19 1957 3 = true := by decide +kernel
private theorem line19_1960 : batch plan19 1960 3 = true := by decide +kernel
private theorem line19_1963 : batch plan19 1963 3 = true := by decide +kernel
private theorem line19_1966 : batch plan19 1966 3 = true := by decide +kernel
private theorem line19_1969 : batch plan19 1969 3 = true := by decide +kernel
private theorem line19_1972 : batch plan19 1972 3 = true := by decide +kernel
private theorem line19_1975 : batch plan19 1975 3 = true := by decide +kernel
private theorem line19_1978 : batch plan19 1978 3 = true := by decide +kernel
private theorem line19_1981 : batch plan19 1981 3 = true := by decide +kernel

theorem check19_48 : RangeOK plan19 1948 1984 :=
  (stitch (stitch (stitch (ofBatch line19_1948) (stitch (ofBatch line19_1951) (ofBatch line19_1954))) (stitch (ofBatch line19_1957) (stitch (ofBatch line19_1960) (ofBatch line19_1963)))) (stitch (stitch (ofBatch line19_1966) (stitch (ofBatch line19_1969) (ofBatch line19_1972))) (stitch (ofBatch line19_1975) (stitch (ofBatch line19_1978) (ofBatch line19_1981)))))

#print axioms SunPack.check19_48
end SunPack
