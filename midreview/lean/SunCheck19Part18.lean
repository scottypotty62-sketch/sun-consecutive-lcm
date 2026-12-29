import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_868 : batch plan19 868 3 = true := by decide +kernel
private theorem line19_871 : batch plan19 871 3 = true := by decide +kernel
private theorem line19_874 : batch plan19 874 3 = true := by decide +kernel
private theorem line19_877 : batch plan19 877 3 = true := by decide +kernel
private theorem line19_880 : batch plan19 880 3 = true := by decide +kernel
private theorem line19_883 : batch plan19 883 3 = true := by decide +kernel
private theorem line19_886 : batch plan19 886 3 = true := by decide +kernel
private theorem line19_889 : batch plan19 889 3 = true := by decide +kernel
private theorem line19_892 : batch plan19 892 3 = true := by decide +kernel
private theorem line19_895 : batch plan19 895 3 = true := by decide +kernel
private theorem line19_898 : batch plan19 898 3 = true := by decide +kernel
private theorem line19_901 : batch plan19 901 3 = true := by decide +kernel

theorem check19_18 : RangeOK plan19 868 904 :=
  (stitch (stitch (stitch (ofBatch line19_868) (stitch (ofBatch line19_871) (ofBatch line19_874))) (stitch (ofBatch line19_877) (stitch (ofBatch line19_880) (ofBatch line19_883)))) (stitch (stitch (ofBatch line19_886) (stitch (ofBatch line19_889) (ofBatch line19_892))) (stitch (ofBatch line19_895) (stitch (ofBatch line19_898) (ofBatch line19_901)))))

#print axioms SunPack.check19_18
end SunPack
