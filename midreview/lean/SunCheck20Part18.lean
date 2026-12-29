import SunMasks20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_920 : batch plan20 920 4 = true := by decide +kernel
private theorem line20_924 : batch plan20 924 4 = true := by decide +kernel
private theorem line20_928 : batch plan20 928 4 = true := by decide +kernel
private theorem line20_932 : batch plan20 932 4 = true := by decide +kernel
private theorem line20_936 : batch plan20 936 4 = true := by decide +kernel
private theorem line20_940 : batch plan20 940 4 = true := by decide +kernel
private theorem line20_944 : batch plan20 944 4 = true := by decide +kernel
private theorem line20_948 : batch plan20 948 4 = true := by decide +kernel
private theorem line20_952 : batch plan20 952 4 = true := by decide +kernel
private theorem line20_956 : batch plan20 956 4 = true := by decide +kernel

theorem check20_18 : RangeOK plan20 920 960 :=
  (stitch (stitch (stitch (ofBatch line20_920) (ofBatch line20_924)) (stitch (ofBatch line20_928) (stitch (ofBatch line20_932) (ofBatch line20_936)))) (stitch (stitch (ofBatch line20_940) (ofBatch line20_944)) (stitch (ofBatch line20_948) (stitch (ofBatch line20_952) (ofBatch line20_956)))))

#print axioms SunPack.check20_18
end SunPack
