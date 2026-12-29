import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_292 : batch plan19 292 3 = true := by decide +kernel
private theorem line19_295 : batch plan19 295 3 = true := by decide +kernel
private theorem line19_298 : batch plan19 298 3 = true := by decide +kernel
private theorem line19_301 : batch plan19 301 3 = true := by decide +kernel
private theorem line19_304 : batch plan19 304 3 = true := by decide +kernel
private theorem line19_307 : batch plan19 307 3 = true := by decide +kernel
private theorem line19_310 : batch plan19 310 3 = true := by decide +kernel
private theorem line19_313 : batch plan19 313 3 = true := by decide +kernel
private theorem line19_316 : batch plan19 316 3 = true := by decide +kernel
private theorem line19_319 : batch plan19 319 3 = true := by decide +kernel
private theorem line19_322 : batch plan19 322 3 = true := by decide +kernel
private theorem line19_325 : batch plan19 325 3 = true := by decide +kernel

theorem check19_2 : RangeOK plan19 292 328 :=
  (stitch (stitch (stitch (ofBatch line19_292) (stitch (ofBatch line19_295) (ofBatch line19_298))) (stitch (ofBatch line19_301) (stitch (ofBatch line19_304) (ofBatch line19_307)))) (stitch (stitch (ofBatch line19_310) (stitch (ofBatch line19_313) (ofBatch line19_316))) (stitch (ofBatch line19_319) (stitch (ofBatch line19_322) (ofBatch line19_325)))))

#print axioms SunPack.check19_2
end SunPack
