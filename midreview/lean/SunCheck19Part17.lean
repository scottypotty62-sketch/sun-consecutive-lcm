import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_832 : batch plan19 832 3 = true := by decide +kernel
private theorem line19_835 : batch plan19 835 3 = true := by decide +kernel
private theorem line19_838 : batch plan19 838 3 = true := by decide +kernel
private theorem line19_841 : batch plan19 841 3 = true := by decide +kernel
private theorem line19_844 : batch plan19 844 3 = true := by decide +kernel
private theorem line19_847 : batch plan19 847 3 = true := by decide +kernel
private theorem line19_850 : batch plan19 850 3 = true := by decide +kernel
private theorem line19_853 : batch plan19 853 3 = true := by decide +kernel
private theorem line19_856 : batch plan19 856 3 = true := by decide +kernel
private theorem line19_859 : batch plan19 859 3 = true := by decide +kernel
private theorem line19_862 : batch plan19 862 3 = true := by decide +kernel
private theorem line19_865 : batch plan19 865 3 = true := by decide +kernel

theorem check19_17 : RangeOK plan19 832 868 :=
  (stitch (stitch (stitch (ofBatch line19_832) (stitch (ofBatch line19_835) (ofBatch line19_838))) (stitch (ofBatch line19_841) (stitch (ofBatch line19_844) (ofBatch line19_847)))) (stitch (stitch (ofBatch line19_850) (stitch (ofBatch line19_853) (ofBatch line19_856))) (stitch (ofBatch line19_859) (stitch (ofBatch line19_862) (ofBatch line19_865)))))

#print axioms SunPack.check19_17
end SunPack
