# Source screening at the complete theorem

We read every one of the 1,743 input sources in the CP10 SunResolution dependency inventory, including all 203 regenerated packet modules. A literal whole-word search for unsafe, opaque, axiom, sorry, sorryAx, admit, native_decide, ofReduceBool, ofReduceNat, implemented_by, extern, run_tac, elab, macro and run_cmd matched only two occurrences of the word axiom. Both appear in explanatory comments on line 10 of midreview/lean/SunFour.lean and lean/SunExact.lean.

This is a source hygiene check. The evidence for the theorem's logical dependencies is the compiler's printed axiom list on the actual declaration, together with a check of the formula. The screen excludes the standard libraries and says nothing about the security of a compromised toolchain.
