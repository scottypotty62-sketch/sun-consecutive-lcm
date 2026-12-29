import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_1952 : batch plan32 1952 4 = true := by decide +kernel
private theorem line32_1956 : batch plan32 1956 4 = true := by decide +kernel
private theorem line32_1960 : batch plan32 1960 4 = true := by decide +kernel
private theorem line32_1964 : batch plan32 1964 4 = true := by decide +kernel
private theorem line32_1968 : batch plan32 1968 4 = true := by decide +kernel
private theorem line32_1972 : batch plan32 1972 4 = true := by decide +kernel
private theorem line32_1976 : batch plan32 1976 4 = true := by decide +kernel
private theorem line32_1980 : batch plan32 1980 4 = true := by decide +kernel
private theorem line32_1984 : batch plan32 1984 4 = true := by decide +kernel
private theorem line32_1988 : batch plan32 1988 4 = true := by decide +kernel
private theorem line32_1992 : batch plan32 1992 4 = true := by decide +kernel
private theorem line32_1996 : batch plan32 1996 4 = true := by decide +kernel

theorem check32_31 : RangeOK plan32 1952 2000 :=
  (stitch (stitch (stitch (ofBatch line32_1952) (stitch (ofBatch line32_1956) (ofBatch line32_1960))) (stitch (ofBatch line32_1964) (stitch (ofBatch line32_1968) (ofBatch line32_1972)))) (stitch (stitch (ofBatch line32_1976) (stitch (ofBatch line32_1980) (ofBatch line32_1984))) (stitch (ofBatch line32_1988) (stitch (ofBatch line32_1992) (ofBatch line32_1996)))))

#print axioms SunPack.check32_31
end SunPack
