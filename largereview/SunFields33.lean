import SunRebase
import SunSectors33P01
import SunSectors33P02
import SunSectors33P03
import SunSectors33P04
import SunSectors33P05
import SunSectors33P06
import SunSectors33P07
import SunSectors33P08
import SunSectors33P09
import SunSectors33P10
import SunSectors33P11
import SunSectors33P12
import SunSectors33P13

/-! All dyadic denominators for length 33. -/

namespace SunProfile
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem den_matrix33_0 : Denominators matrix33_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (join (join (join (join (join (one sector33_0_128) (one sector33_0_129)) (join (one sector33_0_130) (one sector33_0_131))) (join (join (one sector33_0_132) (one sector33_0_133)) (join (one sector33_0_134) (one sector33_0_135)))) (join (join (join (one sector33_0_136) (one sector33_0_137)) (join (one sector33_0_138) (one sector33_0_139))) (join (join (one sector33_0_140) (one sector33_0_141)) (join (one sector33_0_142) (one sector33_0_143))))) (join (join (join (join (one sector33_0_144) (one sector33_0_145)) (join (one sector33_0_146) (one sector33_0_147))) (join (join (one sector33_0_148) (one sector33_0_149)) (join (one sector33_0_150) (one sector33_0_151)))) (join (join (join (one sector33_0_152) (one sector33_0_153)) (join (one sector33_0_154) (one sector33_0_155))) (join (join (one sector33_0_156) (one sector33_0_157)) (join (one sector33_0_158) (one sector33_0_159)))))) (join (join (join (join (join (one sector33_0_160) (one sector33_0_161)) (join (one sector33_0_162) (one sector33_0_163))) (join (join (one sector33_0_164) (one sector33_0_165)) (join (one sector33_0_166) (one sector33_0_167)))) (join (join (join (one sector33_0_168) (one sector33_0_169)) (join (one sector33_0_170) (one sector33_0_171))) (join (join (one sector33_0_172) (one sector33_0_173)) (join (one sector33_0_174) (one sector33_0_175))))) (join (join (join (join (one sector33_0_176) (one sector33_0_177)) (join (one sector33_0_178) (one sector33_0_179))) (join (join (one sector33_0_180) (one sector33_0_181)) (join (one sector33_0_182) (one sector33_0_183)))) (join (join (join (one sector33_0_184) (one sector33_0_185)) (join (one sector33_0_186) (one sector33_0_187))) (join (join (one sector33_0_188) (one sector33_0_189)) (join (one sector33_0_190) (one sector33_0_191))))))) (join (join (join (join (join (join (one sector33_0_192) (one sector33_0_193)) (join (one sector33_0_194) (one sector33_0_195))) (join (join (one sector33_0_196) (one sector33_0_197)) (join (one sector33_0_198) (one sector33_0_199)))) (join (join (join (one sector33_0_200) (one sector33_0_201)) (join (one sector33_0_202) (one sector33_0_203))) (join (join (one sector33_0_204) (one sector33_0_205)) (join (one sector33_0_206) (one sector33_0_207))))) (join (join (join (join (one sector33_0_208) (one sector33_0_209)) (join (one sector33_0_210) (one sector33_0_211))) (join (join (one sector33_0_212) (one sector33_0_213)) (join (one sector33_0_214) (one sector33_0_215)))) (join (join (join (one sector33_0_216) (one sector33_0_217)) (join (one sector33_0_218) (one sector33_0_219))) (join (join (one sector33_0_220) (one sector33_0_221)) (join (one sector33_0_222) (one sector33_0_223)))))) (join (join (join (join (join (one sector33_0_224) (one sector33_0_225)) (join (one sector33_0_226) (one sector33_0_227))) (join (join (one sector33_0_228) (one sector33_0_229)) (join (one sector33_0_230) (one sector33_0_231)))) (join (join (join (one sector33_0_232) (one sector33_0_233)) (join (one sector33_0_234) (one sector33_0_235))) (join (join (one sector33_0_236) (one sector33_0_237)) (join (one sector33_0_238) (one sector33_0_239))))) (join (join (join (join (one sector33_0_240) (one sector33_0_241)) (join (one sector33_0_242) (one sector33_0_243))) (join (join (one sector33_0_244) (one sector33_0_245)) (join (one sector33_0_246) (one sector33_0_247)))) (join (join (join (one sector33_0_248) (one sector33_0_249)) (join (one sector33_0_250) (one sector33_0_251))) (join (join (one sector33_0_252) (one sector33_0_253)) (join (one sector33_0_254) (one sector33_0_255))))))))

theorem cert33 : Certified fields33 := (cons den_matrix33_0 nil)

#print axioms SunProfile.cert33

end SunProfile
