import SunMasks20

/-!
At length 20 all schedules use D₀ ≤ 4, giving a sufficient budget of
4·(4000−120−2). The larger initial checks can also be retained.
-/

namespace SunPack

def thin20 : Plan := { plan20 with budget := 15512 }

end SunPack
