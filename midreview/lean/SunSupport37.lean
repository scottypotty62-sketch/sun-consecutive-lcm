import SunFields
import SunNet35
import SunSupplement37

/-! Shared divisor profile for the length 37 schedules. -/

namespace SunProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def p37 : Grid := ⟨30361250415426176557755924480000000,110,0,6,110,0x4700006300006900006300002200003600003600006b00006b00006b0000d00000d000018d00018d00018d0002890002890002890002890000000000000007d00007d00007d0000bcf000bcf000bcf000bcf000bcf000bcf000bcf00000000193e00193e00193e001aa700293b00293b00293b00293b00293b00293b0000000000000039410039410039410039410045f80045f80045f80045f80045f80045f80045f80000000000000000000045f80044a200405e0039410038cd0038920037e600369a00342f002ff10029370000000000000000000019a400193e0017fa0015c90013cf001343001235001070000dc2000a610006e30000000000000008940007ad00064b00054d00048f0003780002600001740000d100006c00011300010e0000d000009d00007b00006100004400002b000018000002000000000000000000000000000000000000⟩

private def scale37 : List Lift := [
  ⟨0,1,6,6⟩,⟨0,1,7,7⟩,⟨0,1,8,8⟩,⟨0,1,9,9⟩,
  ⟨0,1,10,10⟩,⟨0,1,11,11⟩,⟨0,1,12,12⟩,⟨0,1,13,13⟩,
  ⟨0,1,14,14⟩,⟨0,1,15,15⟩,⟨0,1,16,16⟩,⟨0,1,17,17⟩,
  ⟨0,1,18,18⟩,⟨0,1,19,19⟩,⟨0,1,20,20⟩,⟨0,1,21,21⟩,
  ⟨0,1,22,22⟩,⟨0,1,23,23⟩,⟨0,1,24,24⟩,⟨0,1,25,25⟩,
  ⟨0,1,26,26⟩,⟨0,1,27,27⟩,⟨0,1,28,28⟩,⟨0,1,29,29⟩,
  ⟨0,1,30,30⟩,⟨0,1,31,31⟩,⟨0,1,32,32⟩,⟨0,1,33,33⟩,
  ⟨0,1,34,34⟩,⟨0,1,35,35⟩,⟨0,1,36,36⟩,⟨0,1,37,37⟩,
  ⟨0,1,38,38⟩,⟨0,1,39,39⟩,⟨0,1,40,40⟩,⟨0,1,41,41⟩,
  ⟨0,1,42,42⟩,⟨0,1,43,43⟩,⟨0,1,44,44⟩,⟨0,1,45,45⟩,
  ⟨0,1,46,46⟩,⟨0,1,47,47⟩,⟨0,1,48,48⟩,⟨0,1,49,49⟩,
  ⟨0,1,50,50⟩,⟨0,1,51,51⟩,⟨0,1,52,52⟩,⟨0,1,53,53⟩,
  ⟨0,1,54,54⟩,⟨0,1,55,55⟩,⟨0,1,56,56⟩,⟨0,1,57,57⟩,
  ⟨0,1,58,58⟩,⟨0,2,58,58⟩,⟨0,4,58,58⟩,⟨0,9,57,58⟩,
  ⟨0,18,57,58⟩,⟨0,36,57,58⟩,⟨0,4,62,62⟩,⟨0,9,61,62⟩,
  ⟨0,18,61,62⟩,⟨0,36,61,62⟩,⟨0,9,64,65⟩,⟨0,18,64,65⟩,
  ⟨0,36,64,65⟩,⟨0,4,69,69⟩,⟨0,9,68,69⟩,⟨0,18,68,69⟩,
  ⟨0,36,68,69⟩,⟨0,36,69,70⟩,⟨0,9,72,73⟩,⟨0,18,72,73⟩,
  ⟨0,36,72,73⟩,⟨0,36,73,74⟩,⟨0,9,76,77⟩,⟨0,18,76,77⟩,
  ⟨0,36,76,77⟩,⟨0,9,79,80⟩,⟨0,18,79,80⟩,⟨0,36,79,80⟩,
  ⟨0,36,80,81⟩,⟨0,36,81,82⟩,⟨0,18,83,84⟩,⟨0,36,83,84⟩,
  ⟨0,36,84,85⟩,⟨0,36,85,86⟩,⟨0,36,86,87⟩,⟨0,36,87,88⟩,
  ⟨0,36,88,89⟩,⟨0,18,90,91⟩,⟨0,36,90,91⟩,⟨0,18,92,93⟩,
  ⟨0,36,92,93⟩,⟨0,36,93,94⟩,⟨0,36,94,95⟩,⟨0,36,95,96⟩,
  ⟨0,36,96,97⟩,⟨0,36,97,98⟩,⟨0,36,98,99⟩,⟨0,36,99,100⟩,
  ⟨0,36,100,101⟩,⟨1,1,107,107⟩,⟨1,1,108,108⟩,⟨1,1,109,109⟩,
  ⟨1,1,110,110⟩]

private def p37_0 : Grid := change p37 4341658809405943247759097200640000000

private theorem t37_0 : Denominators p37_0 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_0 nil)) (by decide +kernel)

private def p37_1 : Grid := change p37 1973481277002701476254135091200000000

private theorem t37_1 : Denominators p37_1 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_1 nil)) (by decide +kernel)

private def p37_2 : Grid := change p37 2762873787803782066755789127680000000

private theorem t37_2 : Denominators p37_2 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_2 nil)) (by decide +kernel)

private def p37_3 : Grid := change p37 3157570043204322362006616145920000000

private theorem t37_3 : Denominators p37_3 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_3 nil)) (by decide +kernel)

private def p37_4 : Grid := change p37 13419672683618370038528118620160000000

private theorem t37_4 : Denominators p37_4 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_4 nil)) (by decide +kernel)

private def p37_5 : Grid := change p37 1335895018278751768541260677120000000

private theorem t37_5 : Denominators p37_5 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_5 nil)) (by decide +kernel)

private def p37_6 : Grid := change p37 1669868772848439710676575846400000000

private theorem t37_6 : Denominators p37_6 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_6 nil)) (by decide +kernel)

private def p37_7 : Grid := change p37 3552266298604862657257443164160000000

private theorem t37_7 : Denominators p37_7 :=
  rebase (xs := scale37) (cons net35 (cons proofh37_7 nil)) (by decide +kernel)

private def fields37 : List Grid := [p37_0,p37_1,p37_2,p37_3,p37_4,p37_5,p37_6,p37_7]

private theorem cert37 : Certified fields37 := (cons t37_0 (cons t37_1 (cons t37_2 (cons t37_3 (cons t37_4 (cons t37_5 (cons t37_6 (cons t37_7 nil))))))))

theorem field37 : Field 37 p37 :=
  shared cert37 (by decide +kernel)

#print axioms field37
end SunProfile
