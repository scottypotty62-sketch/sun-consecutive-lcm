# Build and scope of the Lean check

The three files in snapshot/left-to-solve are the original sources matching the pull request's Git blobs. The nearby snapshot/verification records are the earlier local checker outputs. They are not GitHub merge receipts. The new standalone build in lean/ renames the two colliding OMA.solution declarations to OMA.shortH1 and OMA.shortH2. In SunQuestion the corrected question is recorded as a proposition instead of an unproved theorem. SunReduction uses this same proposition directly where the original submission takes the type of the upstream main theorem. In H1 the stricter standalone mode disables Lean's default automatic implicit binders. It therefore needs the previously implicit parameter F declared explicitly as a natural number on the helper divSum_zero. The original default-mode receipt is unchanged. The other edits are confined to imports, name references and axiom printing. The script check_sources.py verifies these edits exactly.

The original formal-conjectures environment used Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 (v4.33.1). The release binary used for this replay had archive SHA-256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 on Linux x86-64. The standalone source for the corrected question uses the proposition from Git blob 4c0f9fff38a6b992f553b63acbf27809edb5de07. To audit it, use the corrected declaration linked in the literature record.

## Quick start for the final result

Use an unmodified extraction and a prepared Mathlib project at the revision above. Set PROJECT to its absolute path. This example selects the entire proof plus the duplicate statement check. See the final section for an alternative that can resume after a pause.

~~~sh
unset SIEVE16_ROWS
sha256sum --quiet -c SHA256SUMS
python3 track/check_sources.py
python3 track/closure.py SunResolution | cmp - track/SunResolution.tsv
python3 track/rebuild.py --project "$PROJECT" --only SunTargetCheck
~~~

The last command can take many hours. It builds project modules in a new temporary directory. No precompiled project objects are distributed. The dependency count is 1,743 for the main proof and 1,744 with the duplicate statement check. Reports describing individual checkpoints below document the sequence of intermediate results.

## Reproduction

From an unmodified extraction check the package before any runs. A fresh Mathlib clone or another prepared Lake project at the pinned version will work. The following is an example for a prepared project. First install Lean and populate the project's dependencies and official Mathlib cache. Set PROJECT to the absolute path of that project.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 track/rebuild.py --list
python3 track/rebuild.py --project "$PROJECT"
~~~

Pass --only SunBase to select a single module with its dependencies. Once SunExact is included, --only SunExact checks the integrated short lengths and conditional full result. The two earlier independent standalone files in the archived kernel are optional via --archive. The replay uses a temporary directory, calls Lean directly, and rebuilds the new work in import order. The first versions are memory intensive. The large short proof modules can take many minutes, so build sequentially. The source archive excludes compiled objects. The logs from the review runs are evidence of individual checks, not trusted inputs.

## What the check means

The submitted R2 conclusion takes four propositions as inputs. The integrated short proofs discharge H1 and H2 when both are present. The minimum and factorial band apply to all k ≥ 3. SunIndependent gives two separate ways to finish an individual length given suitable data at that length. This isolates failures and makes incremental verification possible. SunRows supplies the exact one-length version of the H3 predicate. SunBlock and SunBase state the precise link for H4. A theorem's list of axioms should be read together with its type. A Lean proof of an implication is not a proof of its premises. In particular, neither a script log nor a formalized correctness lemma for a verifier establishes that the required input table passes that verifier.

## Integrated results

Select --only SunRange to check the complete answer for k ≥ 4096 without the extensive short tables. The exact formula appears without custom definitions in the statement of SunRange.exact_large. The clean import order, SHA-256 hashes of its 40 inputs, timings and axiom output are in track/range01/. Run sha256sum --quiet -c track/range01/sources.sha256 from the extraction root to compare those sources. This build started with no compiled project files. It used the official Lean distribution and pinned Mathlib cache. It is a second compilation, not a separate implementation of Lean's kernel.

Select --only SunRemaining for the statement that includes 3 through 11 and the finite conditional theorem. The declaration SunRemaining.extremes does not use a missing hypothesis. The declaration SunRemaining.conditional requires SunRemaining.Task. The latter is an explicitly finite sufficient condition. It is not certified by this reduction alone.

The first range check also passed an additional Lean kernel replay from an empty environment, including imported declarations. The files fresh.log, fresh.exit and fresh.time in track/range01/ record the result (exit 0) of leanchecker -v --fresh SunRange. This is the Lean distribution's own declaration replay. It does not constitute a different proof assistant or independent verification by a human.

For the new k ≥ 50 proof, select --only SunFifty. Its dependencies include the large-range geometry, all seven cyclic rows and the 13 groups of individually checked lengths. The first pass over the groups is summarized in finite-sheets.log. Selecting --only SunProgress also imports the short proofs and all common lemmas. This is the first combined theorem spanning both 3–11 and 50 onward. The historical SunRemaining.Task is superseded by the shorter sufficient condition in SunProgress.finite.

Processing a large record may temporarily use several GiB of memory. The script runs one Lean process at a time and can display many warnings from earlier sources. Review both exit status and the target's printed axiom list. All proof files are independent of the supplied sample logs. Rebuilding within a new Lake project may require installing the compiler matching the provided version.

## Fourth checkpoint

Use --only SunLocks for the combined proof across 3–12, 23–32 and 35 onward. The theorem SunLocks.except_two requires two further block witnesses to derive the submitted H4. Modules SunJoin23 through SunJoin32 combine the 69 local schedule proofs with every leaf of the new decision trees. See adaptive.log, joins.log and blocks-sheets.log. The earlier finite-sheets.log records the third checkpoint, before the batch checker exported both the exact result and the stronger block witnesses. SunKeepFifty is the latter interface. Regeneration of all 13 revised batches produced identical source bytes.

For the length-12 proof use --only SunDozen. The modular check in smallreview/h3 has its own build record. SunAnchor, SunPolicy21 and SunPolicy22 support the experimental extensions. The exact scope of additional modules is recorded in TRACKER.md.

## Fifth checkpoint

Use --only SunFourth to rebuild H4, or --only SunTwentyTwo for the combined theorem that also includes length 22 and the short range. The lean/SunFourth.log and lean/SunTwentyTwo.log files carry the printed axiom lists. Schedule data, owner tree and theorems connecting them are required dependencies.

During the first length-22 queue, the shell wrapper was edited to add a search path for unrelated length-13 files. A shell parse error occurred after the last successful compile. track/check22.log ends at the final PASS for SunAdaptive22. Its source checksum was rechecked and SunJoin22 and SunTwentyTwo each compiled independently afterward. No failed Lean command is counted as a proof.

The combined theorem at CP07 uses --only SunAfter14, covering 3–14 and every length from 20 onward. This includes all required sources from smallreview/h13. SunAfter13.using_covers reduces the original H3 to progression certificates at lengths 14 through 22. The different statement SunAfter13.remaining asks for the exact result at lengths 14 through 21, since 22 has been proved by a second method.

### Generated local proofs at lengths 15 and 16

The hundreds of megabytes of generated local modules are represented by source generators, original arithmetic data and SHA-256 registries. The replay command recognizes verified.tsv in largereview/sieve15/ and build.tsv in smallreview/k16/. A list may show Sieve15R or Sieve16R modules whose source files will be generated on demand. When the selected import graph uses those modules, the build creates their sources in a temporary tree, verifies the registered hashes, and checks the proofs with Lean. Only successful row checks in the registry enter the build. The mere ability to generate all the packets does not prove their soundness. The global interval proof, row checks and final join must all pass. See each directory for the independent arithmetic replay.

Use --only SunCanonical to check the equivalence of the original certificate and the fixed-period condition. The regenerated length-15 source digests for an isolated CP07 extraction are in track/regen07. The earlier SunFinite kernel replay is documented in track/range02.

### Inspection without a Lean installation

Run python3 track/closure.py followed by the name of the combined module from TRACKER.md. This prints a tab-separated list of the project sources in dependency order. The generated entries take their digests from the compiler registries. Existing generated source files are checked against those values. External libraries such as Mathlib are excluded. This list allows a quick comparison of versions. It does not check the mathematics. For that use the actual rebuild command above.

The length-19 and length-18 joins are SunJoin19 and SunJoin18. Use --only SunRemaining1617 for the proof that also includes 15. This module establishes the exact theorem except for lengths 16 and 17. Separate replays of selected compiled modules are recorded under track/joins.

Use --only SunRemaining16 for the integrated proof through 15 and from 17 onward. The only missing input to its remaining theorem is the exact threshold for length 16. The new proof for 17 joins the two starting choices and all terminal cases.

## Complete theorem

Run python3 track/rebuild.py --project /path/to/mathlib --only SunResolution in the extracted archive to build the complete theorem. Use python3 track/closure.py SunResolution to inspect project source identities without compiling. The statements to check are SunResolution.formula and SunResolution.original. SunCertificateScope is an independent auxiliary result about the narrower H3 strategy. It is not required by SunResolution.

### Target identity

Use --only SunTargetCheck to check a fresh copy of the upstream predicate and theorem in a separate namespace. The file adds the combined proof as an import. The body of the theorem applies SunResolution.original without a conversion lemma. The check_sources.py script reverses the namespace, added import, proof line and axiom diagnostic to compare with the upstream source digest. The check uses the corrected LCM version and does not involve the separate product question.

The file track/SunResolution.tsv records the project dependencies for the combined formula. Recompute it with python3 track/closure.py SunResolution and compare the text. Its 1,743 modules include 203 generated packet modules. This is a source inventory, not a clean-build receipt.

### Restartable serial build for a reviewer

A clean build is large. Use Python 3.10 or newer with assertions enabled, Bash, GNU coreutils, cmp and awk. Keep python3 on PATH and prepare the pinned Lake project first. Unset SIEVE16_ROWS. Allow at least 3 GiB free for scratch in addition to the toolchain and Mathlib. Plan on 8–12 GiB available memory. One module used approximately 5.63 GiB peak RSS. Individual recorded times summed to about 25.3 hours across the original parallel runs. That sum includes contention and is not a wall-clock prediction. Allow many hours for an independent serial build.

For a resumable alternative to rebuild.py on Linux, choose a fresh private build directory outside the archive on the same machine. Do not use anyone else's precompiled files. Run this from the extracted archive after verifying the manifest.

~~~sh
unset SIEVE16_ROWS
python3 track/resume.py "$HOME/sun-check" --project "$PROJECT" --target SunTargetCheck
~~~

The optional --limit 3 pauses after three new modules. Repeat the command without the limit to continue. The script keeps successful compiler outputs, hashes and logs, checks their identities before resuming, and regenerates the two large sets of packet sources on first use. Reuse a directory only with the same archive, target, compiler, external libraries and machine. A changed library installation at the same path is not automatically detected. Use a fresh directory after any such change. The cache is a convenience for a reviewer controlling the host, not a trust mechanism. The original rebuild.py remains available for a clean one-shot run.

The resumable script was smoke-tested on a clean extraction of CP10 with the updated driver. It paused after one, two and three modules of the full target. A separate run compiled SunQuestion, reused the matching output and rejected a deliberate source change in the temporary build directory. The final RuntimeError in resumetest.log is the expected negative test. This exercise does not count as an end-to-end rebuild. The source-generation test is separate.
