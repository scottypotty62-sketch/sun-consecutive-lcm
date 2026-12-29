import SunExc40

namespace SunProfile
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem chkh40_0_16 : tile h40_0 16 0x10e70ca94747fcb33f0412bd000000000001ffd83a8757a777550fd455e000000000000d060ab46352ab86e13b79fac00000000011ba0f5bf16e4992cc3ee14be23c00000000473 = true := by decide +kernel
private theorem chkh40_0_17 : tile h40_0 17 0x4743c6ae09f13e3202c510bc0000000000070e70ca94747fcb33f0412bd000000000001a2b1d69ed5aeb5dbb73e416900000000023b = true := by decide +kernel
private theorem chkh40_0_18 : tile h40_0 18 0x4b56470fc15e1d2d8de644e40000000000071eff889d8b4e2602df9dfa4000000000001a4e0d5ce6cfa2758897d402800000000023b = true := by decide +kernel
private theorem chkh40_0_19 : tile h40_0 19 0x4e20958b991f3ab3fb7389d00000000000072d591c3f057874b63799139000000000001a636e4f926b903ab83571f3c00000000023b = true := by decide +kernel
private theorem chkh40_0_20 : tile h40_0 20 0x52665db93b7eefe9d333db596000000000073f9c92525b22aa54a792d6b000000000001a890eb2fde465e7afda3602c00000000023b = true := by decide +kernel
private theorem chkh40_0_21 : tile h40_0 21 0x572ab38ad3097445a210c6300000000000074ed4ca0d2285d7035a384ea000000000001aa876a2e0e30fff48e0a3faa00000000023b = true := by decide +kernel
private theorem chkh40_0_22 : tile h40_0 22 0x15f92a0f4310c8829eb87ec2800000000001ad12cc6e136aa1ddfd6031f800000000023b = true := by decide +kernel
private theorem chkh40_0_23 : tile h40_0 23 0x16edbc957da23566e8677924000000000001af15ec69d8dad23c78afeb0e80000000023b = true := by decide +kernel
private theorem chkh40_0_24 : tile h40_0 24 0x17f88af9606f665ff2f7d01a000000000001b0d45d773fb384b07d28362200000000023b = true := by decide +kernel
private theorem chkh40_0_25 : tile h40_0 25 0x656a4bf7abafec337a18706e00000000000786a2ebb9fd9c2583e941b11000000000001b23984b52b941373b3eed89800000000023b = true := by decide +kernel
private theorem chkh40_0_26 : tile h40_0 26 0x19d9d721039b463f51518612000000000001b4bc64f16dc1e1397cedfd0600000000023b = true := by decide +kernel
private theorem chkh40_0_27 : tile h40_0 27 0x1ae7f4cec50f539044f6cf76000000000001b6eee92627a9f5468ccd3ce640000000023b = true := by decide +kernel
private theorem chkh40_0_28 : tile h40_0 28 0x1bc1787f1158917c92983454000000000001b8b48d92bd96aa9b680daa3800000000023b = true := by decide +kernel
private theorem chkh40_0_29 : tile h40_0 29 0x1cf9cc8fe7e91eea22e26944000000000001ba987028b2d76c06fc96a75c00000000023b = true := by decide +kernel
private theorem chkh40_0_30 : tile h40_0 30 0x1df6adb7b88b3ff7efb5c420800000000001bc9db1d1d37dbf335d93056800000000023b = true := by decide +kernel
private theorem chkh40_0_31 : tile h40_0 31 0x7d8fcbc4ecf230a141d51d7c000000000007e4ed8e8e9bedf99aec982b4000000000001be0ad11c08a7dbcb299074f800000000023b = true := by decide +kernel

theorem arch40_0_0 : Tiles h40_0 16 32 :=
  (join (join (join (join (one chkh40_0_16) (one chkh40_0_17)) (join (one chkh40_0_18) (one chkh40_0_19))) (join (join (one chkh40_0_20) (one chkh40_0_21)) (join (one chkh40_0_22) (one chkh40_0_23)))) (join (join (join (one chkh40_0_24) (one chkh40_0_25)) (join (one chkh40_0_26) (one chkh40_0_27))) (join (join (one chkh40_0_28) (one chkh40_0_29)) (join (one chkh40_0_30) (one chkh40_0_31)))))
#print axioms arch40_0_0

end SunProfile
