import SunMasks17weak
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line17weak_832 : batch plan17weak 832 4 = true := by decide +kernel
private theorem line17weak_836 : batch plan17weak 836 4 = true := by decide +kernel
private theorem line17weak_840 : batch plan17weak 840 4 = true := by decide +kernel
private theorem line17weak_844 : batch plan17weak 844 4 = true := by decide +kernel
private theorem line17weak_848 : batch plan17weak 848 4 = true := by decide +kernel
private theorem line17weak_852 : batch plan17weak 852 4 = true := by decide +kernel
private theorem line17weak_856 : batch plan17weak 856 4 = true := by decide +kernel
private theorem line17weak_860 : batch plan17weak 860 4 = true := by decide +kernel
private theorem line17weak_864 : batch plan17weak 864 4 = true := by decide +kernel
private theorem line17weak_868 : batch plan17weak 868 4 = true := by decide +kernel
private theorem line17weak_872 : batch plan17weak 872 3 = true := by decide +kernel

theorem check17weak_13 : RangeOK plan17weak 832 875 :=
  (stitch (stitch (stitch (ofBatch line17weak_832) (ofBatch line17weak_836)) (stitch (ofBatch line17weak_840) (stitch (ofBatch line17weak_844) (ofBatch line17weak_848)))) (stitch (stitch (ofBatch line17weak_852) (stitch (ofBatch line17weak_856) (ofBatch line17weak_860))) (stitch (ofBatch line17weak_864) (stitch (ofBatch line17weak_868) (ofBatch line17weak_872)))))

#print axioms SunPack.check17weak_13
end SunPack
