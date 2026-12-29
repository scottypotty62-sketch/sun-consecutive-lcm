import SunThin20
import SunBatches

/-! Kernel checks for a contiguous interval of four-site totals. -/

namespace SunPack
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
private theorem line20_1920 : batch thin20 1920 4 = true := by decide +kernel
private theorem line20_1924 : batch thin20 1924 4 = true := by decide +kernel
private theorem line20_1928 : batch thin20 1928 4 = true := by decide +kernel
private theorem line20_1932 : batch thin20 1932 4 = true := by decide +kernel
private theorem line20_1936 : batch thin20 1936 4 = true := by decide +kernel
private theorem line20_1940 : batch thin20 1940 4 = true := by decide +kernel
private theorem line20_1944 : batch thin20 1944 4 = true := by decide +kernel
private theorem line20_1948 : batch thin20 1948 4 = true := by decide +kernel
private theorem line20_1952 : batch thin20 1952 4 = true := by decide +kernel
private theorem line20_1956 : batch thin20 1956 4 = true := by decide +kernel

theorem check20_43 : RangeOK thin20 1920 1960 :=
  (stitch (stitch (stitch (ofBatch line20_1920) (ofBatch line20_1924)) (stitch (ofBatch line20_1928) (stitch (ofBatch line20_1932) (ofBatch line20_1936)))) (stitch (stitch (ofBatch line20_1940) (ofBatch line20_1944)) (stitch (ofBatch line20_1948) (stitch (ofBatch line20_1952) (ofBatch line20_1956)))))

#print axioms SunPack.check20_43
end SunPack
