import TwelveBridge
import TwelveComplete

/-!
# The mixed-slope cover at length twelve

The high coefficient choices, all low tuples, each modular shift, both
orientations and the complete coverage check are kernel-checked.
-/

theorem SunTwelve.cover : SunRows.Cover 12 :=
  SunTwelve.cover_of_complete SunTwelve.complete

#print axioms SunTwelve.cover
