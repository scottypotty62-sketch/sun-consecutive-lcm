import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_2884 : batch plan19 2884 3 = true := by decide +kernel
private theorem line19_2887 : batch plan19 2887 3 = true := by decide +kernel
private theorem line19_2890 : batch plan19 2890 3 = true := by decide +kernel
private theorem line19_2893 : batch plan19 2893 3 = true := by decide +kernel
private theorem line19_2896 : batch plan19 2896 3 = true := by decide +kernel
private theorem line19_2899 : batch plan19 2899 3 = true := by decide +kernel
private theorem line19_2902 : batch plan19 2902 3 = true := by decide +kernel
private theorem line19_2905 : batch plan19 2905 3 = true := by decide +kernel
private theorem line19_2908 : batch plan19 2908 3 = true := by decide +kernel
private theorem line19_2911 : batch plan19 2911 3 = true := by decide +kernel
private theorem line19_2914 : batch plan19 2914 3 = true := by decide +kernel
private theorem line19_2917 : batch plan19 2917 3 = true := by decide +kernel

theorem check19_74 : RangeOK plan19 2884 2920 :=
  (stitch (stitch (stitch (ofBatch line19_2884) (stitch (ofBatch line19_2887) (ofBatch line19_2890))) (stitch (ofBatch line19_2893) (stitch (ofBatch line19_2896) (ofBatch line19_2899)))) (stitch (stitch (ofBatch line19_2902) (stitch (ofBatch line19_2905) (ofBatch line19_2908))) (stitch (ofBatch line19_2911) (stitch (ofBatch line19_2914) (ofBatch line19_2917)))))

#print axioms SunPack.check19_74
end SunPack
