import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line32_2288 : batch plan32 2288 4 = true := by decide +kernel
private theorem line32_2292 : batch plan32 2292 4 = true := by decide +kernel
private theorem line32_2296 : batch plan32 2296 4 = true := by decide +kernel
private theorem line32_2300 : batch plan32 2300 4 = true := by decide +kernel
private theorem line32_2304 : batch plan32 2304 4 = true := by decide +kernel
private theorem line32_2308 : batch plan32 2308 4 = true := by decide +kernel
private theorem line32_2312 : batch plan32 2312 4 = true := by decide +kernel
private theorem line32_2316 : batch plan32 2316 4 = true := by decide +kernel
private theorem line32_2320 : batch plan32 2320 4 = true := by decide +kernel
private theorem line32_2324 : batch plan32 2324 4 = true := by decide +kernel
private theorem line32_2328 : batch plan32 2328 4 = true := by decide +kernel
private theorem line32_2332 : batch plan32 2332 4 = true := by decide +kernel

theorem check32_38 : RangeOK plan32 2288 2336 :=
  (stitch (stitch (stitch (ofBatch line32_2288) (stitch (ofBatch line32_2292) (ofBatch line32_2296))) (stitch (ofBatch line32_2300) (stitch (ofBatch line32_2304) (ofBatch line32_2308)))) (stitch (stitch (ofBatch line32_2312) (stitch (ofBatch line32_2316) (ofBatch line32_2320))) (stitch (ofBatch line32_2324) (stitch (ofBatch line32_2328) (ofBatch line32_2332)))))

#print axioms SunPack.check32_38
end SunPack
