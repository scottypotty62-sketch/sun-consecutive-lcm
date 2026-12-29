import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_3920 : batch thin20 3920 4 = true := by decide +kernel
private theorem line20_3924 : batch thin20 3924 4 = true := by decide +kernel
private theorem line20_3928 : batch thin20 3928 4 = true := by decide +kernel
private theorem line20_3932 : batch thin20 3932 4 = true := by decide +kernel
private theorem line20_3936 : batch thin20 3936 4 = true := by decide +kernel
private theorem line20_3940 : batch thin20 3940 4 = true := by decide +kernel
private theorem line20_3944 : batch thin20 3944 4 = true := by decide +kernel
private theorem line20_3948 : batch thin20 3948 4 = true := by decide +kernel
private theorem line20_3952 : batch thin20 3952 4 = true := by decide +kernel
private theorem line20_3956 : batch thin20 3956 4 = true := by decide +kernel

theorem check20_93 : RangeOK thin20 3920 3960 :=
  (stitch (stitch (stitch (ofBatch line20_3920) (ofBatch line20_3924)) (stitch (ofBatch line20_3928) (stitch (ofBatch line20_3932) (ofBatch line20_3936)))) (stitch (stitch (ofBatch line20_3940) (ofBatch line20_3944)) (stitch (ofBatch line20_3948) (stitch (ofBatch line20_3952) (ofBatch line20_3956)))))

#print axioms SunPack.check20_93
end SunPack
