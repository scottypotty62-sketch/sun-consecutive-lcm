import SunMasks
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line23_592 : batch plan23 592 4 = true := by decide +kernel
private theorem line23_596 : batch plan23 596 4 = true := by decide +kernel
private theorem line23_600 : batch plan23 600 4 = true := by decide +kernel
private theorem line23_604 : batch plan23 604 4 = true := by decide +kernel
private theorem line23_608 : batch plan23 608 4 = true := by decide +kernel
private theorem line23_612 : batch plan23 612 4 = true := by decide +kernel
private theorem line23_616 : batch plan23 616 4 = true := by decide +kernel
private theorem line23_620 : batch plan23 620 4 = true := by decide +kernel
private theorem line23_624 : batch plan23 624 4 = true := by decide +kernel
private theorem line23_628 : batch plan23 628 4 = true := by decide +kernel
private theorem line23_632 : batch plan23 632 4 = true := by decide +kernel
private theorem line23_636 : batch plan23 636 4 = true := by decide +kernel

theorem check23_8 : RangeOK plan23 592 640 :=
  (stitch (stitch (stitch (ofBatch line23_592) (stitch (ofBatch line23_596) (ofBatch line23_600))) (stitch (ofBatch line23_604) (stitch (ofBatch line23_608) (ofBatch line23_612)))) (stitch (stitch (ofBatch line23_616) (stitch (ofBatch line23_620) (ofBatch line23_624))) (stitch (ofBatch line23_628) (stitch (ofBatch line23_632) (ofBatch line23_636)))))

#print axioms SunPack.check23_8
end SunPack
