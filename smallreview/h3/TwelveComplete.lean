import TwelveSound
import TStrip00
import TStrip01
import TStrip02
import TStrip03
import TStrip04
import TStrip05
import TStrip06
import TStrip07
import TStrip08
import TStrip09
import TStrip10
import TStrip11
import TStrip12
import TStrip13
import TStrip14
import TStrip15
import TStrip16
import TStrip17

namespace SunTwelve
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option Elab.async false

theorem complete : Complete := by
  intro a h
  match a with
  | 0 => exact ⟨marks0, checked0⟩
  | 1 => exact ⟨marks1, checked1⟩
  | 2 => exact ⟨marks2, checked2⟩
  | 3 => exact ⟨marks3, checked3⟩
  | 4 => exact ⟨marks4, checked4⟩
  | 5 => exact ⟨marks5, checked5⟩
  | 6 => exact ⟨marks6, checked6⟩
  | 7 => exact ⟨marks7, checked7⟩
  | 8 => exact ⟨marks8, checked8⟩
  | 9 => exact ⟨marks9, checked9⟩
  | 10 => exact ⟨marks10, checked10⟩
  | 11 => exact ⟨marks11, checked11⟩
  | 12 => exact ⟨marks12, checked12⟩
  | 13 => exact ⟨marks13, checked13⟩
  | 14 => exact ⟨marks14, checked14⟩
  | 15 => exact ⟨marks15, checked15⟩
  | 16 => exact ⟨marks16, checked16⟩
  | 17 => exact ⟨marks17, checked17⟩
  | _ + 18 => omega

#print axioms complete
end SunTwelve
