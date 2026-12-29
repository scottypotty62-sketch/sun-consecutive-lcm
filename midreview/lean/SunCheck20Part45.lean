import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_2000 : batch thin20 2000 4 = true := by decide +kernel
private theorem line20_2004 : batch thin20 2004 4 = true := by decide +kernel
private theorem line20_2008 : batch thin20 2008 4 = true := by decide +kernel
private theorem line20_2012 : batch thin20 2012 4 = true := by decide +kernel
private theorem line20_2016 : batch thin20 2016 4 = true := by decide +kernel
private theorem line20_2020 : batch thin20 2020 4 = true := by decide +kernel
private theorem line20_2024 : batch thin20 2024 4 = true := by decide +kernel
private theorem line20_2028 : batch thin20 2028 4 = true := by decide +kernel
private theorem line20_2032 : batch thin20 2032 4 = true := by decide +kernel
private theorem line20_2036 : batch thin20 2036 4 = true := by decide +kernel

theorem check20_45 : RangeOK thin20 2000 2040 :=
  (stitch (stitch (stitch (ofBatch line20_2000) (ofBatch line20_2004)) (stitch (ofBatch line20_2008) (stitch (ofBatch line20_2012) (ofBatch line20_2016)))) (stitch (stitch (ofBatch line20_2020) (ofBatch line20_2024)) (stitch (ofBatch line20_2028) (stitch (ofBatch line20_2032) (ofBatch line20_2036)))))

#print axioms SunPack.check20_45
end SunPack
