import SunTables

/-!
# A local certificate at length 21, TSV row 11146.
Independent generated positive support for [13495907,13495985) before the slope shift.
The raw row has modulus 55440, starts [20891] and slope 974160.
This file certifies local moments only. It does not assert global coverage.
-/

open Finset SunLocal SunSupports

namespace Demo21

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def d : Fin 21 → ℕ := ![4199, 4199, 1326, 1326, 79625, 212992, 78, 28431, 1, 1375, 1, 49, 1, 78, 9750, 78, 28431, 1326, 10829, 524875, 46189]

def G0_0 : Finset (Fin 21) := (∅ : Finset (Fin 21)) ∪ {1}
def c0_0 : Sparse := [(0,1,[0])]
theorem h0_0 : Plane d G0_0 4199 4199 1 (state c0_0) := by
  exact (startOK d 1).sparse (i:=1) (m:=4199) c0_0 (by decide +kernel) (by decide +kernel)

def G0_1 : Finset (Fin 21) := G0_0 ∪ {5}
def c0_1 : Sparse := [(0,1,[0])]
theorem h0_1 : Plane d G0_1 217191 1069159 1 (state c0_1) := by
  exact h0_0.sparse (i:=5) (m:=212992) c0_1 (by decide +kernel) (by decide +kernel)

def G0_2 : Finset (Fin 21) := G0_1 ∪ {9}
def c0_2 : Sparse := [(0,1,[0])]
theorem h0_2 : Plane d G0_2 218566 1081534 1 (state c0_2) := by
  exact h0_1.sparse (i:=9) (m:=1375) c0_2 (by decide +kernel) (by decide +kernel)

def G0_3 : Finset (Fin 21) := G0_2 ∪ {18}
def c0_3 : Sparse := [(0,1,[0])]
theorem h0_3 : Plane d G0_3 229395 1276456 1 (state c0_3) := by
  exact h0_2.sparse (i:=18) (m:=10829) c0_3 (by decide +kernel) (by decide +kernel)

def G0_4 : Finset (Fin 21) := G0_3 ∪ {20}
def c0_4 : Sparse := [(0,1,[0])]
theorem h0_4 : Plane d G0_4 275584 2200236 1 (state c0_4) := by
  exact h0_3.sparse (i:=20) (m:=46189) c0_4 (by decide +kernel) (by decide +kernel)

def G0_5 : Finset (Fin 21) := G0_4 ∪ {19}
def c0_5 : Sparse := [(0,1,[0])]
theorem h0_5 : Plane d G0_5 800459 12172861 1 (state c0_5) := by
  exact h0_4.sparse (i:=19) (m:=524875) c0_5 (by decide +kernel) (by decide +kernel)

def G0_6 : Finset (Fin 21) := G0_5 ∪ {16}
def c0_6 : Sparse := [(0,1,[0])]
theorem h0_6 : Plane d G0_6 828890 12627757 1 (state c0_6) := by
  exact h0_5.sparse (i:=16) (m:=28431) c0_6 (by decide +kernel) (by decide +kernel)

def G0_7 : Finset (Fin 21) := G0_6 ∪ {7}
def c0_7 : Sparse := [(0,1,[0])]
theorem h0_7 : Plane d G0_7 857321 12826774 1 (state c0_7) := by
  exact h0_6.sparse (i:=7) (m:=28431) c0_7 (by decide +kernel) (by decide +kernel)

def G0_8 : Finset (Fin 21) := G0_7 ∪ {4}
def c0_8 : Sparse := [(0,1,[0])]
theorem h0_8 : Plane d G0_8 936946 13145274 1 (state c0_8) := by
  exact h0_7.sparse (i:=4) (m:=79625) c0_8 (by decide +kernel) (by decide +kernel)

def G0_9 : Finset (Fin 21) := G0_8 ∪ {0}
def c0_9 : Sparse := [(0,1,[0])]
theorem h0_9 : Plane d G0_9 941145 13145274 1 (state c0_9) := by
  exact h0_8.sparse (i:=0) (m:=4199) c0_9 (by decide +kernel) (by decide +kernel)

def G0_10 : Finset (Fin 21) := G0_9 ∪ {12}
def c0_10 : Sparse := [(0,1,[0]), (1,4096,[1]), (2,(0x1 <<< 24),[2]), (3,(0x1 <<< 36),[3]), (4,(0x1 <<< 48),[4]), (5,(0x1 <<< 60),[5]), (6,(0x1 <<< 72),[6]), (7,(0x1 <<< 84),[7]), (8,(0x1 <<< 96),[8]), (9,(0x1 <<< 108),[9]), (10,(0x1 <<< 120),[10]), (11,(0x1 <<< 132),[11]), (13,(0x1 <<< 156),[13]), (14,(0x1 <<< 168),[14]), (15,(0x1 <<< 180),[15]), (17,(0x1 <<< 204),[17]), (19,(0x1 <<< 228),[19]), (20,(0x1 <<< 240),[20]), (21,(0x1 <<< 252),[21]), (23,(0x1 <<< 276),[23]), (24,(0x1 <<< 288),[24]), (26,(0x1 <<< 312),[26]), (27,(0x1 <<< 324),[27]), (29,(0x1 <<< 348),[29]), (31,(0x1 <<< 372),[31]), (32,(0x1 <<< 384),[32]), (34,(0x1 <<< 408),[34]), (35,(0x1 <<< 420),[35]), (39,(0x1 <<< 468),[39]), (41,(0x1 <<< 492),[41]), (43,(0x1 <<< 516),[43]), (44,(0x1 <<< 528),[44]), (47,(0x1 <<< 564),[47]), (48,(0x1 <<< 576),[48]), (49,(0x1 <<< 588),[49]), (53,(0x1 <<< 636),[53]), (55,(0x1 <<< 660),[55]), (59,(0x1 <<< 708),[59])]
theorem h0_10 : Plane d G0_10 941146 13145286 1 (state c0_10) := by
  exact h0_9.sparse (i:=12) (m:=1) c0_10 (by decide +kernel) (by decide +kernel)

def G0_11 : Finset (Fin 21) := G0_10 ∪ {11}
def c0_11 : Sparse := [(6,(0x1 <<< 72),[0]), (7,(0x1 <<< 84),[0]), (14,(0x1 <<< 168),[0]), (15,(0x1 <<< 180),[0]), (17,(0x1 <<< 204),[0]), (19,(0x1 <<< 228),[0]), (21,(0x1 <<< 252),[0]), (23,(0x1 <<< 276),[0]), (24,(0x1 <<< 288),[0]), (26,(0x1 <<< 312),[0]), (27,(0x1 <<< 324),[0]), (29,(0x1 <<< 348),[0]), (31,(0x1 <<< 372),[0]), (32,(0x1 <<< 384),[0]), (34,(0x1 <<< 408),[0]), (35,(0x1 <<< 420),[0]), (39,(0x1 <<< 468),[0]), (41,(0x1 <<< 492),[0]), (43,(0x1 <<< 516),[0]), (44,(0x1 <<< 528),[0]), (47,(0x1 <<< 564),[0]), (48,(0x1 <<< 576),[0]), (49,(0x2000000000001 <<< 539),[0, 49]), (50,(0x1 <<< 551),[49]), (51,(0x1 <<< 563),[49]), (52,(0x1 <<< 575),[49]), (53,(0x2000000000001 <<< 587),[0, 49]), (54,(0x1 <<< 599),[49]), (55,(0x2000000000001 <<< 611),[0, 49]), (56,(0x1 <<< 623),[49]), (57,(0x1 <<< 635),[49]), (58,(0x1 <<< 647),[49]), (59,(0x2000000000001 <<< 659),[0, 49]), (60,(0x1 <<< 671),[49]), (62,(0x1 <<< 695),[49]), (63,(0x1 <<< 707),[49]), (64,(0x1 <<< 719),[49]), (66,(0x1 <<< 743),[49]), (68,(0x1 <<< 767),[49]), (69,(0x1 <<< 779),[49]), (70,(0x1 <<< 791),[49]), (72,(0x1 <<< 815),[49])]
theorem h0_11 : Plane d G0_11 941195 13145825 1 (state c0_11) := by
  exact h0_10.sparse (i:=11) (m:=49) c0_11 (by decide +kernel) (by decide +kernel)

def G0_12 : Finset (Fin 21) := G0_11 ∪ {10}
def c0_12 : Sparse := [(56,(0x2000000001 <<< 619),[2, 8]), (60,(0x40000000000010883 <<< 652),[1, 4, 6, 9, 26, 34]), (63,(0x20200200a02018d645 <<< 679),[4, 8, 14, 7, 13, 19, 20, 24, 34, 9, 11, 29, 31]), (70,(0x10012f33a18b98e11011 <<< 730),[17, 0, 1, 2, 4, 6, 7, 8, 11, 13, 14, 15, 19, 20, 23, 26, 27, 29, 31, 35, 39, 41, 44, 47, 49, 53, 55]), (71,(0x1 <<< 764),[44]), (72,(0x16290080a10200001 <<< 754),[2, 3, 9, 13, 20, 23, 29, 41, 55, 0, 14, 24]), (76,(0x1008000001 <<< 788),[24, 44, 62]), (81,(0x200000000001000001 <<< 824),[15, 62, 74]), (86,(0x8a20021 <<< 908),[24, 27, 29, 35, 26, 62]), (110,(0x1 <<< 1112),[104])]
theorem h0_12 : Plane d G0_12 941196 13145835 1 (state c0_12) := by
  exact h0_11.sparse (i:=10) (m:=1) c0_12 (by decide +kernel) (by decide +kernel)

def G0_13 : Finset (Fin 21) := G0_12 ∪ {8}
def c0_13 : Sparse := [(125,(0x3fffffffffffffffffff <<< 1170),[55, 62, 53, 39, 65, 44, 49, 69, 15, 54])]
theorem h0_13 : Plane d G0_13 941197 13145843 1 (state c0_13) := by
  exact h0_12.sparse (i:=8) (m:=1) c0_13 (by decide +kernel) (by decide +kernel)

def bits0 : ℕ := (0x3fffffffffffffffffff <<< 1170)
theorem a0 : Cloud d G0_13 941322 13145843 1 bits0 := h0_13 125

def G1_0 : Finset (Fin 21) := (∅ : Finset (Fin 21)) ∪ {13}
def c1_0 : Sparse := [(3,(0x1 <<< 39),[3])]
theorem h1_0 : Plane d G1_0 78 1014 78 (state c1_0) := by
  exact (startOK d 78).sparse (i:=13) (m:=78) c1_0 (by decide +kernel) (by decide +kernel)

def G1_1 : Finset (Fin 21) := G1_0 ∪ {2}
def c1_1 : Sparse := [(122,(0x1 <<< 277),[119])]
theorem h1_1 : Plane d G1_1 1404 3666 78 (state c1_1) := by
  exact h1_0.sparse (i:=2) (m:=1326) c1_1 (by decide +kernel) (by decide +kernel)

def G1_2 : Finset (Fin 21) := G1_1 ∪ {17}
def c1_2 : Sparse := [(241,(0x1 <<< 2300),[119])]
theorem h1_2 : Plane d G1_2 2730 26208 78 (state c1_2) := by
  exact h1_1.sparse (i:=17) (m:=1326) c1_2 (by decide +kernel) (by decide +kernel)

def G1_3 : Finset (Fin 21) := G1_2 ∪ {14}
def c1_3 : Sparse := [(241,(0x1 <<< 2300),[0])]
theorem h1_3 : Plane d G1_3 12480 162708 78 (state c1_3) := by
  exact h1_2.sparse (i:=14) (m:=9750) c1_3 (by decide +kernel) (by decide +kernel)

def G1_4 : Finset (Fin 21) := G1_3 ∪ {3}
def c1_4 : Sparse := [(241,(0x1 <<< 2300),[0])]
theorem h1_4 : Plane d G1_4 13806 166686 78 (state c1_4) := by
  exact h1_3.sparse (i:=3) (m:=1326) c1_4 (by decide +kernel) (by decide +kernel)

def G1_5 : Finset (Fin 21) := G1_4 ∪ {15}
def c1_5 : Sparse := [(242,(0x1 <<< 2315),[1])]
theorem h1_5 : Plane d G1_5 13884 167856 78 (state c1_5) := by
  exact h1_4.sparse (i:=15) (m:=78) c1_5 (by decide +kernel) (by decide +kernel)

def G1_6 : Finset (Fin 21) := G1_5 ∪ {6}
def c1_6 : Sparse := [(242,(0x1 <<< 2315),[0])]
theorem h1_6 : Plane d G1_6 13962 168324 78 (state c1_6) := by
  exact h1_5.sparse (i:=6) (m:=78) c1_6 (by decide +kernel) (by decide +kernel)

def bits1 : ℕ := (0x1 <<< 2315)
theorem a1 : Cloud d G1_6 32838 168324 78 bits1 := h1_6 242

theorem part0 : Full d G0_13 941322 13145843 1 bits0 := a0.unit

def r1 : Rects := [(0x3fffffffffffffffffff,[15])]
def w1 : ℕ := (0x1 <<< 2330)
theorem merge1 : Blocks 78 bits0 bits1 w1 :=
  blocksOfRects r1 (by decide +kernel) (by decide +kernel)
theorem part1 : Full d (G0_13 ∪ G1_6) 974160 13314167 78 w1 := by
  exact part0.merge a1 (by decide +kernel) (by decide +kernel) merge1

theorem supported : Span d 974160 13495907 13495985 := by
  have h := part1
  have e : (G0_13 ∪ G1_6) = univ := by decide +kernel
  rw [e] at h
  exact h.stripe (lo:=2330) (hi:=2331) (by decide +kernel) (by decide +kernel)

end Demo21

#print axioms Demo21.supported
