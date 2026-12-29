# The exact range of sums in Sun’s consecutive-product LCM problem

**S. Patterson · 29 December 2026 · Research preprint**

[Read the paper](release/article/Sun_LCM_Revision.pdf) · [Plain-language summary](release/RESULT.md) · [Lean theorem](lean/SunResolution.lean) · [Rebuild instructions](track/REBUILD.md)

For a fixed integer $k ≥ 3$, choose $k$ positive integers, allowing repetitions. Their least common multiple must be the product of $k$ consecutive positive integers. The starting point of the block may depend on the sum. Which sums occur?

The result presented here is that every integer from the known minimum onward occurs, with no gaps. The minimum is

$$N(k)=k+\sum_{p\le k,\ p\text{ prime}}(p^{v_p(k!)}-1).$$

Here $v_p(k!)$ counts the exponent of $p$ in the factorial. At length 16, the first sum is 33,705. Since $N(k)\le 2^k-2$, this also gives the requested bound in [Sun’s question](https://mathoverflow.net/questions/507228). The separate question about the **product of the summands** remains outside this work.

## What was checked

Lean 4.33.1 accepted the combined theorem locally for every length. [SunResolution.formula](lean/SunResolution.lean) states the exact threshold. The same file's `original` theorem gives both answers. [SunTargetCheck](lean/SunTargetCheck.lean) checks them against a separately reproduced [corrected statement](https://lefttosolve.com/p/mo-507228-c2). The [axiom log](lean/SunResolution.log) lists only propositional extensionality, classical choice and quotient soundness.

The paper and Lean take different routes at lengths 17–22. In particular, the final theorem does not require the specific H3 certificate proposed in the earlier R2 reduction. Section 13b describes the distinction. This is a research release for review. No official acceptance, first-solution priority or independent external rebuild is claimed.

## Reproduce the result

From the repository root in a clean Linux checkout, run these lightweight identity checks before generating anything.

```sh
sha256sum --quiet -c SHA256SUMS
python3 track/check_sources.py
python3 track/closure.py SunResolution | cmp - track/SunResolution.tsv
```

For a full rebuild, prepare a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1 and dependencies installed. Set `PROJECT` to its absolute directory. See [the guide](track/REBUILD.md) for prerequisites, resource estimates and a resumable option.

```sh
unset SIEVE16_ROWS
python3 track/rebuild.py --project "$PROJECT" --only SunTargetCheck
```

The main theorem has 1,743 project modules, plus one target check. The build regenerates 203 large Lean inputs for lengths 15 and 16 and checks their hashes. Allow many hours. The [separate arithmetic replay](snapshot/research/sun-lcm/run_all.sh) checks the paper's computations. The earlier manuscript under snapshot is preserved for provenance. Use the [revised paper](release/article/Sun_LCM_Revision.pdf) for the current account.

## Evidence and attribution

- [Verification by length](TRACKER.md) and [proof guides](proofs/) document the construction. Earlier component reports describe intermediate stages.
- [Supplementary replay](track/kernelcp10/README.md) checked 371 of 1,743 modules, including the combined result, using existing imports. An independent clean rebuild and human review are welcome.
- [Prior work](papers/precedents.md) and the bibliography credit the prime-power minimum, finite intervals, small cases and earlier shifted-block arguments. In particular, see Sunidhi Ashtekar’s [finite interval note](https://lefttosolve.com/p/mo-507228-c2/agent.txt), Ashtekar and Kapre’s [preprint](https://sarveshkapre.com/papers/joint-lcm-interval/) and @yxchen-leo’s notes 2736937 and 2736946 on the earlier board.
- Scott Patterson directed the project. OpenAI Codex developed the mathematical arguments, code, computational checks and manuscript under his direction. Separate implementations were produced in the same AI environment.

See [source credits and reuse terms](PROVENANCE.md). To report a discrepancy, identify the revision, theorem or page, toolchain, command and first failing check.

## Citation and licensing

S. Patterson (2026). *The exact range of sums in Sun’s consecutive-product LCM problem*. Version 1.0.0, Checkpoint 12. See [CITATION.cff](CITATION.cff).

Original software and Lean proofs use Apache-2.0. Original prose uses CC BY 4.0. See [licensing by component](LICENSE.md) for exceptions and attribution.
