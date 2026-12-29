import SunCover15
import Sieve15Bridge
import Sieve15R001
import Sieve15R002
import Sieve15R003
import Sieve15R004
import Sieve15R005
import Sieve15R006
import Sieve15R007
import Sieve15R008
import Sieve15R009
import Sieve15R010
import Sieve15R011
import Sieve15R012
import Sieve15R013
import Sieve15R014
import Sieve15R015
import Sieve15R016
import Sieve15R017
import Sieve15R018
import Sieve15R019
import Sieve15R020
import Sieve15R021
import Sieve15R022
import Sieve15R023
import Sieve15R024
import Sieve15R025
import Sieve15R026
import Sieve15R027
import Sieve15R028
import Sieve15R029
import Sieve15R030
import Sieve15R031
import Sieve15R032
import Sieve15R033
import Sieve15R034
import Sieve15R035
import Sieve15R036
import Sieve15R037
import Sieve15R038
import Sieve15R039
import Sieve15R040
import Sieve15R041
import Sieve15R042
import Sieve15R043
import Sieve15R044
import Sieve15R045
import Sieve15R046
import Sieve15R047
import Sieve15R048
import Sieve15R049
import Sieve15R050
import Sieve15R051
import Sieve15R052
import Sieve15R053
import Sieve15R054
import Sieve15R055
import Sieve15R056
import Sieve15R057
import Sieve15R058
import Sieve15R059
import Sieve15R060
import Sieve15R061
import Sieve15R062
import Sieve15R063
import Sieve15R064
import Sieve15R065
import Sieve15R066
import Sieve15R067
import Sieve15R068
import Sieve15R069
import Sieve15R070
import Sieve15R071
import Sieve15R072
import Sieve15R073
import Sieve15R074
import Sieve15R075
import Sieve15R076
import Sieve15R077
import Sieve15R078
import Sieve15R079
import Sieve15R080
import Sieve15R081
import Sieve15R082
import Sieve15R083
import Sieve15R084
import Sieve15R085
import Sieve15R086
import Sieve15R087
import Sieve15R088
import Sieve15R089
import Sieve15R090
import Sieve15R091
import Sieve15R092
import Sieve15R093
import Sieve15R094
import Sieve15R095
import Sieve15R096
import Sieve15R097
import Sieve15R098
import Sieve15R099
import Sieve15R100
import Sieve15R101
import Sieve15R102
import Sieve15R103
import Sieve15R104
import Sieve15R105
import Sieve15R106
import Sieve15R107
import Sieve15R108
import Sieve15R109
import Sieve15R110
import Sieve15R111
import Sieve15R112
import Sieve15R113
import Sieve15R114
import Sieve15R115
import Sieve15R116
import Sieve15R117
import Sieve15R118
import Sieve15R119
import Sieve15R120
import Sieve15R121
import Sieve15R122
import Sieve15R123
import Sieve15R124
import Sieve15R125
import Sieve15R126

/-!
# Unconditional interval cover at length fifteen

The companion interval path consumes precisely these 502 local results.
Every input is obtained from its own kernel-verified packet.
-/

namespace SunFifteen

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem cover : SunRows.Cover 15 :=
  SunBands.cover15
    (band check1) (band check2) (band check3) (band check4)
    (band check5) (band check6) (band check7) (band check8)
    (band check9) (band check10) (band check11) (band check12)
    (band check13) (band check14) (band check15) (band check16)
    (band check17) (band check18) (band check19) (band check20)
    (band check21) (band check22) (band check23) (band check24)
    (band check25) (band check26) (band check27) (band check28)
    (band check29) (band check30) (band check31) (band check32)
    (band check33) (band check34) (band check35) (band check36)
    (band check37) (band check38) (band check39) (band check40)
    (band check41) (band check42) (band check43) (band check44)
    (band check45) (band check46) (band check47) (band check48)
    (band check49) (band check50) (band check51) (band check52)
    (band check53) (band check54) (band check55) (band check56)
    (band check57) (band check58) (band check59) (band check60)
    (band check61) (band check62) (band check63) (band check64)
    (band check65) (band check66) (band check67) (band check68)
    (band check69) (band check70) (band check71) (band check72)
    (band check73) (band check74) (band check75) (band check76)
    (band check77) (band check79) (band check80) (band check81)
    (band check82) (band check83) (band check84) (band check85)
    (band check86) (band check87) (band check88) (band check89)
    (band check90) (band check91) (band check92) (band check93)
    (band check94) (band check95) (band check96) (band check97)
    (band check98) (band check99) (band check100) (band check101)
    (band check102) (band check103) (band check104) (band check105)
    (band check106) (band check107) (band check108) (band check109)
    (band check110) (band check111) (band check112) (band check113)
    (band check114) (band check115) (band check116) (band check117)
    (band check118) (band check119) (band check120) (band check121)
    (band check122) (band check123) (band check124) (band check125)
    (band check126) (band check127) (band check128) (band check129)
    (band check130) (band check131) (band check132) (band check133)
    (band check134) (band check135) (band check136) (band check137)
    (band check138) (band check139) (band check140) (band check141)
    (band check142) (band check143) (band check144) (band check145)
    (band check146) (band check147) (band check148) (band check149)
    (band check150) (band check151) (band check152) (band check153)
    (band check154) (band check155) (band check156) (band check157)
    (band check158) (band check159) (band check160) (band check161)
    (band check162) (band check163) (band check164) (band check165)
    (band check166) (band check167) (band check168) (band check169)
    (band check170) (band check171) (band check172) (band check173)
    (band check175) (band check177) (band check178) (band check179)
    (band check180) (band check181) (band check182) (band check184)
    (band check185) (band check186) (band check187) (band check189)
    (band check190) (band check191) (band check192) (band check193)
    (band check194) (band check195) (band check196) (band check197)
    (band check198) (band check199) (band check200) (band check201)
    (band check202) (band check203) (band check205) (band check206)
    (band check207) (band check208) (band check209) (band check210)
    (band check211) (band check212) (band check213) (band check214)
    (band check215) (band check216) (band check217) (band check218)
    (band check219) (band check220) (band check221) (band check222)
    (band check223) (band check224) (band check225) (band check226)
    (band check227) (band check228) (band check229) (band check230)
    (band check231) (band check232) (band check233) (band check234)
    (band check235) (band check237) (band check238) (band check239)
    (band check240) (band check241) (band check242) (band check243)
    (band check244) (band check245) (band check246) (band check247)
    (band check248) (band check249) (band check251) (band check252)
    (band check254) (band check255) (band check256) (band check257)
    (band check258) (band check259) (band check260) (band check261)
    (band check262) (band check263) (band check264) (band check265)
    (band check266) (band check267) (band check268) (band check270)
    (band check271) (band check272) (band check273) (band check274)
    (band check275) (band check276) (band check277) (band check278)
    (band check280) (band check281) (band check282) (band check283)
    (band check284) (band check285) (band check286) (band check287)
    (band check288) (band check289) (band check291) (band check292)
    (band check293) (band check294) (band check295) (band check296)
    (band check297) (band check298) (band check299) (band check300)
    (band check301) (band check302) (band check306) (band check307)
    (band check308) (band check309) (band check310) (band check311)
    (band check312) (band check313) (band check314) (band check315)
    (band check316) (band check317) (band check318) (band check319)
    (band check320) (band check321) (band check322) (band check323)
    (band check324) (band check325) (band check326) (band check327)
    (band check328) (band check329) (band check330) (band check331)
    (band check332) (band check333) (band check334) (band check335)
    (band check336) (band check337) (band check338) (band check339)
    (band check340) (band check341) (band check342) (band check343)
    (band check344) (band check345) (band check346) (band check347)
    (band check348) (band check349) (band check350) (band check351)
    (band check352) (band check353) (band check354) (band check355)
    (band check356) (band check357) (band check358) (band check359)
    (band check360) (band check361) (band check362) (band check363)
    (band check364) (band check366) (band check367) (band check368)
    (band check369) (band check370) (band check371) (band check372)
    (band check373) (band check374) (band check375) (band check376)
    (band check377) (band check378) (band check379) (band check380)
    (band check381) (band check382) (band check383) (band check384)
    (band check385) (band check386) (band check387) (band check388)
    (band check389) (band check390) (band check391) (band check392)
    (band check394) (band check395) (band check396) (band check397)
    (band check398) (band check399) (band check400) (band check401)
    (band check402) (band check403) (band check404) (band check405)
    (band check406) (band check407) (band check409) (band check410)
    (band check411) (band check412) (band check413) (band check414)
    (band check415) (band check416) (band check417) (band check418)
    (band check419) (band check420) (band check421) (band check422)
    (band check423) (band check424) (band check425) (band check427)
    (band check428) (band check429) (band check430) (band check431)
    (band check432) (band check433) (band check434) (band check435)
    (band check436) (band check437) (band check438) (band check439)
    (band check440) (band check441) (band check442) (band check443)
    (band check444) (band check445) (band check446) (band check447)
    (band check448) (band check449) (band check450) (band check451)
    (band check452) (band check453) (band check454) (band check455)
    (band check456) (band check457) (band check458) (band check459)
    (band check460) (band check461) (band check462) (band check463)
    (band check464) (band check465) (band check466) (band check467)
    (band check468) (band check469) (band check470) (band check471)
    (band check472) (band check473) (band check474) (band check475)
    (band check476) (band check477) (band check478) (band check479)
    (band check480) (band check481) (band check482) (band check483)
    (band check484) (band check485) (band check486) (band check487)
    (band check488) (band check489) (band check490) (band check491)
    (band check492) (band check493) (band check494) (band check495)
    (band check496) (band check497) (band check498) (band check499)
    (band check500) (band check501) (band check502) (band check503)
    (band check504) (band check505) (band check506) (band check507)
    (band check508) (band check509) (band check510) (band check511)
    (band check512) (band check513) (band check514) (band check515)
    (band check516) (band check517) (band check518) (band check519)
    (band check520) (band check521)

#print axioms SunFifteen.cover
end SunFifteen
