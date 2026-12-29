import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_1984 : batch plan19 1984 3 = true := by decide +kernel
private theorem line19_1987 : batch plan19 1987 3 = true := by decide +kernel
private theorem line19_1990 : batch plan19 1990 3 = true := by decide +kernel
private theorem line19_1993 : batch plan19 1993 3 = true := by decide +kernel
private theorem line19_1996 : batch plan19 1996 3 = true := by decide +kernel
private theorem line19_1999 : batch plan19 1999 3 = true := by decide +kernel
private theorem line19_2002 : batch plan19 2002 3 = true := by decide +kernel
private theorem line19_2005 : batch plan19 2005 3 = true := by decide +kernel
private theorem line19_2008 : batch plan19 2008 3 = true := by decide +kernel
private theorem line19_2011 : batch plan19 2011 3 = true := by decide +kernel
private theorem line19_2014 : batch plan19 2014 3 = true := by decide +kernel
private theorem line19_2017 : batch plan19 2017 3 = true := by decide +kernel

theorem check19_49 : RangeOK plan19 1984 2020 :=
  (stitch (stitch (stitch (ofBatch line19_1984) (stitch (ofBatch line19_1987) (ofBatch line19_1990))) (stitch (ofBatch line19_1993) (stitch (ofBatch line19_1996) (ofBatch line19_1999)))) (stitch (stitch (ofBatch line19_2002) (stitch (ofBatch line19_2005) (ofBatch line19_2008))) (stitch (ofBatch line19_2011) (stitch (ofBatch line19_2014) (ofBatch line19_2017)))))

#print axioms SunPack.check19_49
end SunPack
