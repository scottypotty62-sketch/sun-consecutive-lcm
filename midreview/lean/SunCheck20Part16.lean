import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_840 : batch plan20 840 4 = true := by decide +kernel
private theorem line20_844 : batch plan20 844 4 = true := by decide +kernel
private theorem line20_848 : batch plan20 848 4 = true := by decide +kernel
private theorem line20_852 : batch plan20 852 4 = true := by decide +kernel
private theorem line20_856 : batch plan20 856 4 = true := by decide +kernel
private theorem line20_860 : batch plan20 860 4 = true := by decide +kernel
private theorem line20_864 : batch plan20 864 4 = true := by decide +kernel
private theorem line20_868 : batch plan20 868 4 = true := by decide +kernel
private theorem line20_872 : batch plan20 872 4 = true := by decide +kernel
private theorem line20_876 : batch plan20 876 4 = true := by decide +kernel

theorem check20_16 : RangeOK plan20 840 880 :=
  (stitch (stitch (stitch (ofBatch line20_840) (ofBatch line20_844)) (stitch (ofBatch line20_848) (stitch (ofBatch line20_852) (ofBatch line20_856)))) (stitch (stitch (ofBatch line20_860) (ofBatch line20_864)) (stitch (ofBatch line20_868) (stitch (ofBatch line20_872) (ofBatch line20_876)))))

#print axioms SunPack.check20_16
end SunPack
