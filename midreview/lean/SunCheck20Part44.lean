import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1960 : batch thin20 1960 4 = true := by decide +kernel
private theorem line20_1964 : batch thin20 1964 4 = true := by decide +kernel
private theorem line20_1968 : batch thin20 1968 4 = true := by decide +kernel
private theorem line20_1972 : batch thin20 1972 4 = true := by decide +kernel
private theorem line20_1976 : batch thin20 1976 4 = true := by decide +kernel
private theorem line20_1980 : batch thin20 1980 4 = true := by decide +kernel
private theorem line20_1984 : batch thin20 1984 4 = true := by decide +kernel
private theorem line20_1988 : batch thin20 1988 4 = true := by decide +kernel
private theorem line20_1992 : batch thin20 1992 4 = true := by decide +kernel
private theorem line20_1996 : batch thin20 1996 4 = true := by decide +kernel

theorem check20_44 : RangeOK thin20 1960 2000 :=
  (stitch (stitch (stitch (ofBatch line20_1960) (ofBatch line20_1964)) (stitch (ofBatch line20_1968) (stitch (ofBatch line20_1972) (ofBatch line20_1976)))) (stitch (stitch (ofBatch line20_1980) (ofBatch line20_1984)) (stitch (ofBatch line20_1988) (stitch (ofBatch line20_1992) (ofBatch line20_1996)))))

#print axioms SunPack.check20_44
end SunPack
