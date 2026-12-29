# A bit-parallel check of the short intervals at length fifteen

Prepared 29 December 2026 for Scott Patterson with OpenAI Codex.

## Scope

The data here are the original length-15 arithmetic progressions and the ordered short intervals needed by the companion global coverage proof. Each row uses a list of multiplier choices subject to factorial and prime-power conditions. Two disjoint sets of positions supply increments at step one and at step q respectively. Each choice simultaneously prescribes its total and its first moment. A packet records enough choices to cover every integer in all requested moment intervals of that row.

The bit-parallel proof uses twenty-bit lanes. A selector supplies one permitted increment at each active site in each lane. Independent lane sums verify both the total and the moment for every requested lane at once. The generic verification lemmas are shared with the length-16 project. The grouping into panels covers the interval remainders and provides enough translated high moments for each such remainder. No probabilistic checks or native evaluation are used. The Python search constructs candidate witnesses only.

A fully joined proof also needs an arithmetic bridge converting packet validity to a progression and a global interval proof combining all required progressions. In a partial checkpoint, neither a successful search nor a set of individual checked packets implies the complete length-15 theorem. STATUS.md and verified.tsv state exactly which packet sources have passed.

## Regeneration

Use Python 3.10 or later, the main project's Lean version and its configured library search path. Unpack these files into a separate working directory. The following single command regenerates the 126 Lean packet files beside this README. It checks the bundled manifest and all packet hashes registered in verified.tsv, leaves no intermediate data and refuses to overwrite conflicting files.

```sh
python3 -B regenerate15.py
```

For serial compilation of the registered files and all available bridge and join declarations, run the following command after compiling the external dependencies below. It also repeats the independent Python verification.

```sh
python3 -B regenerate15.py --crosscheck --check
```

A partial checkpoint can contain unchecked rows. The helper generates all rows by default and reports the exact number with registered hashes. Use `--registered-only` to write only the registered modules. Optionally pass `--cache rows` to keep compressed rows between runs. Use an empty cache for a fresh regeneration.

For separate manual steps, start with the raw TSV and the demand file.

```sh
python3 -B discover.py k15.tsv rows
python3 -B render.py k15.tsv rows .
```

Regeneration produces Sieve15R001.lean through Sieve15R126.lean. The final file contains two rows and all earlier files contain four each. The Lean source hashes are independent of compression metadata. Recheck only the completed batches in a partial checkpoint as follows.

```sh
tail -n +2 verified.tsv | while IFS="$(printf '\t')" read -r m ids digest axioms
do
  printf '%s  %s.lean\n' "$digest" "$m" | sha256sum -c - || exit 1
done
```

## An independent arithmetic replay

Once the candidate packets have been regenerated, run the following from this directory.

```sh
python3 -B crosscheck.py k15.tsv needed15.json rows
```

The second verifier reads the actual selector columns and menus from the packet data. It recalculates all factorial capacities, prime-power requirements and baseline charges. For each active site it partitions requested moments by the binary selector, verifies the selected coefficient, then adds the individual charge and moment in separate binary planes. Carries move between binary planes within each moment. This avoids using the Lean checker's encodings for twenty-bit lanes, selector spreading and counters.

The local coverage check also takes a different path. Let A and B be the verified sets of first moments for the two groups of increments. The attainable moment has the form W + a + q b with a in A and b in B. For every remainder e modulo q the script computes the union of B shifted by j over all j with q j + e in A. It partitions remainders as it goes and checks complete inclusion of every requested quotient in each union. This calculation ignores the packet's panel lists.

For the global check, the script expands all certified intervals modulo their row periods and includes each interval's reflection. Indeed, reversal sends position i to 14−i, sends the start R to −R−14 modulo 840 and preserves both the reversed guard and the sum S. This negates S R plus the moment modulo 840 S. Thus a half-open integer interval [a,b) contributes the reflected interval [1−b,1−a). Sorting these periodic copies and scanning their union verifies every integer in the common period. The Python check is an independent test of the candidate arithmetic. The formal proof uses only the Lean declarations and the standard kernel.

## Kernel check order

Use SievePacket from the companion length-16 project unchanged. With that module on LEAN_PATH, compile Sieve15BandData and Sieve15Head. Next compile the regenerated row modules independently. Filenames, declarations and progress in verified.tsv use the original data row identifiers. The shared modules SieveDigits, SieveWires and SieveChoices establish the lane arithmetic. Sieve15Intervals and Sieve15Bridge, when included, prove that the packet meets the progression specification and depend on the companion SunBands15 and SunRasterStep. Sieve15Final, when included, also needs the global SunCover15 and every verified row. The standard per-module command from the working directory is

```sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean"
```

The registry records each verified module and the axiom report printed for its final row. The report for the full conclusion is separate. Retain original module names across all companion projects.
