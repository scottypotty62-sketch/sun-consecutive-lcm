import SunMasks19
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line19_796 : batch plan19 796 3 = true := by decide +kernel
private theorem line19_799 : batch plan19 799 3 = true := by decide +kernel
private theorem line19_802 : batch plan19 802 3 = true := by decide +kernel
private theorem line19_805 : batch plan19 805 3 = true := by decide +kernel
private theorem line19_808 : batch plan19 808 3 = true := by decide +kernel
private theorem line19_811 : batch plan19 811 3 = true := by decide +kernel
private theorem line19_814 : batch plan19 814 3 = true := by decide +kernel
private theorem line19_817 : batch plan19 817 3 = true := by decide +kernel
private theorem line19_820 : batch plan19 820 3 = true := by decide +kernel
private theorem line19_823 : batch plan19 823 3 = true := by decide +kernel
private theorem line19_826 : batch plan19 826 3 = true := by decide +kernel
private theorem line19_829 : batch plan19 829 3 = true := by decide +kernel

theorem check19_16 : RangeOK plan19 796 832 :=
  (stitch (stitch (stitch (ofBatch line19_796) (stitch (ofBatch line19_799) (ofBatch line19_802))) (stitch (ofBatch line19_805) (stitch (ofBatch line19_808) (ofBatch line19_811)))) (stitch (stitch (ofBatch line19_814) (stitch (ofBatch line19_817) (ofBatch line19_820))) (stitch (ofBatch line19_823) (stitch (ofBatch line19_826) (ofBatch line19_829)))))

#print axioms SunPack.check19_16
end SunPack
