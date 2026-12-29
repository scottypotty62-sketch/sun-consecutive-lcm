import SunConditional17
import SunChecks17
import SunChecks17weak

/-! Verified length-17 schedules with both terminal tables supplied. -/
namespace SunCases

theorem case17_1 : Sun17Criterion.Weak 17 1 47185920 4 63 57 0 := route17_1 ⟨SunPack.checked17weak,SunPack.checked17⟩
#print axioms case17_1

theorem case17_2 : Sun17Criterion.Weak 17 1 47185920 5 68 75 0 := route17_2 ⟨SunPack.checked17weak,SunPack.checked17⟩
#print axioms case17_2

theorem case17_3 : Sun17Criterion.Weak 17 1 23592960 4 63 57 0 := route17_3 ⟨SunPack.checked17weak,SunPack.checked17⟩
#print axioms case17_3

theorem case17_4 : Sun17Criterion.Weak 17 1 23592960 5 68 75 0 := route17_4 ⟨SunPack.checked17weak,SunPack.checked17⟩
#print axioms case17_4

theorem case17_5 : Sun17Criterion.High 17 2 94371840 4 55 70 0 := route17_5 SunPack.checked17
#print axioms case17_5

theorem case17_6 : Sun17Criterion.High 17 3 141557760 4 55 70 0 := route17_6 SunPack.checked17
#print axioms case17_6

theorem case17_7 : Sun17Criterion.High 17 1 47185920 5 62 72 0 := route17_7 SunPack.checked17
#print axioms case17_7

theorem case17_8 : Sun17Criterion.High 17 4 188743680 4 55 70 31457280 := route17_8 SunPack.checked17
#print axioms case17_8

theorem case17_9 : Sun17Criterion.High 17 4 62914560 5 62 72 0 := route17_9 SunPack.checked17
#print axioms case17_9

theorem case17_10 : Sun17Criterion.High 17 6 56623104 5 62 72 0 := route17_10 SunPack.checked17
#print axioms case17_10

theorem case17_11 : Sun17Criterion.High 17 3 70778880 5 80 85 0 := route17_11 SunPack.checked17
#print axioms case17_11

theorem case17_12 : Sun17Criterion.High 17 8 75497472 5 80 85 0 := route17_12 SunPack.checked17
#print axioms case17_12

theorem case17_13 : Sun17Criterion.High 17 48 2264924160 3 80 85 1530920960 := route17_13 SunPack.checked17
#print axioms case17_13

theorem case17_14 : Sun17Criterion.High 17 7 66060288 5 62 72 0 := route17_14 SunPack.checked17
#print axioms case17_14

theorem case17_15 : Sun17Criterion.High 17 16 150994944 4 55 70 0 := route17_15 SunPack.checked17
#print axioms case17_15

theorem case17_16 : Sun17Criterion.High 17 5 39321600 5 62 72 0 := route17_16 SunPack.checked17
#print axioms case17_16

theorem case17_17 : Sun17Criterion.High 17 11 57671680 5 62 72 0 := route17_17 SunPack.checked17
#print axioms case17_17

theorem case17_18 : Sun17Criterion.High 17 2 47185920 5 62 72 0 := route17_18 SunPack.checked17
#print axioms case17_18

theorem case17_19 : Sun17Criterion.High 17 27 63700992 5 62 72 0 := route17_19 SunPack.checked17
#print axioms case17_19

theorem case17_20 : Sun17Criterion.High 17 8 188743680 4 55 70 31457280 := route17_20 SunPack.checked17
#print axioms case17_20

theorem case17_21 : Sun17Criterion.High 17 8 62914560 5 62 72 0 := route17_21 SunPack.checked17
#print axioms case17_21

theorem case17_22 : Sun17Criterion.High 17 5 58982400 5 62 72 0 := route17_22 SunPack.checked17
#print axioms case17_22

theorem case17_23 : Sun17Criterion.High 17 5 117964800 4 55 70 0 := route17_23 SunPack.checked17
#print axioms case17_23

theorem case17_24 : Sun17Criterion.High 17 90 2123366400 3 48 62 1509949440 := route17_24 SunPack.checked17
#print axioms case17_24

theorem case17_25 : Sun17Criterion.High 17 8 37748736 5 62 72 0 := route17_25 SunPack.checked17
#print axioms case17_25

theorem case17_26 : Sun17Criterion.High 17 9 53084160 5 62 72 0 := route17_26 SunPack.checked17
#print axioms case17_26

theorem case17_27 : Sun17Criterion.High 17 16 41943040 5 62 72 0 := route17_27 SunPack.checked17
#print axioms case17_27

theorem case17_28 : Sun17Criterion.High 17 15 176947200 4 55 70 19660800 := route17_28 SunPack.checked17
#print axioms case17_28

theorem case17_29 : Sun17Criterion.High 17 4 10485760 5 62 72 0 := route17_29 SunPack.checked17
#print axioms case17_29

theorem case17_30 : Sun17Criterion.High 17 7 18350080 5 62 72 0 := route17_30 SunPack.checked17
#print axioms case17_30
end SunCases
