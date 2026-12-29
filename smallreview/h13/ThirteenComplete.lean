import HCheck00
import HCheck01
import HCheck02
import HCheck03
import HCheck04
import HCheck05
import HCheck06
import HCheck07
import HCheck08
import HCheck09
import HCheck10
import HCheck11
import HCheck12
import HCheck13
import HCheck14
import HCheck15
import HCheck16
import HCheck17
import ThirteenSound

namespace SunThirteen

theorem complete : Complete := by
  intro a h
  match a with
  | 0 => exact ⟨marks0,marks0,valid0,valid0,checked0⟩
  | 1 => exact ⟨marks1,marks17,valid1,valid17,checked1⟩
  | 2 => exact ⟨marks2,marks16,valid2,valid16,checked2⟩
  | 3 => exact ⟨marks3,marks15,valid3,valid15,checked3⟩
  | 4 => exact ⟨marks4,marks14,valid4,valid14,checked4⟩
  | 5 => exact ⟨marks5,marks13,valid5,valid13,checked5⟩
  | 6 => exact ⟨marks6,marks12,valid6,valid12,checked6⟩
  | 7 => exact ⟨marks7,marks11,valid7,valid11,checked7⟩
  | 8 => exact ⟨marks8,marks10,valid8,valid10,checked8⟩
  | 9 => exact ⟨marks9,marks9,valid9,valid9,checked9⟩
  | 10 => exact ⟨marks10,marks8,valid10,valid8,checked10⟩
  | 11 => exact ⟨marks11,marks7,valid11,valid7,checked11⟩
  | 12 => exact ⟨marks12,marks6,valid12,valid6,checked12⟩
  | 13 => exact ⟨marks13,marks5,valid13,valid5,checked13⟩
  | 14 => exact ⟨marks14,marks4,valid14,valid4,checked14⟩
  | 15 => exact ⟨marks15,marks3,valid15,valid3,checked15⟩
  | 16 => exact ⟨marks16,marks2,valid16,valid2,checked16⟩
  | 17 => exact ⟨marks17,marks1,valid17,valid1,checked17⟩
  | _ + 18 => omega

#print axioms SunThirteen.complete
end SunThirteen
