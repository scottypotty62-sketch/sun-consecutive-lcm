import SunCheck17weakPart01
import SunCheck17weakPart02
import SunCheck17weakPart03
import SunCheck17weakPart04
import SunCheck17weakPart05
import SunCheck17weakPart06
import SunCheck17weakPart07
import SunCheck17weakPart08
import SunCheck17weakPart09
import SunCheck17weakPart10
import SunCheck17weakPart11
import SunCheck17weakPart12
import SunCheck17weakPart13

namespace SunPack

theorem checked17weak : RangeOK plan17weak 256 875 :=
  (stitch (stitch (stitch check17weak_1 (stitch check17weak_2 check17weak_3)) (stitch check17weak_4 (stitch check17weak_5 check17weak_6))) (stitch (stitch check17weak_7 (stitch check17weak_8 check17weak_9)) (stitch (stitch check17weak_10 check17weak_11) (stitch check17weak_12 check17weak_13))))

#print axioms SunPack.checked17weak
end SunPack
