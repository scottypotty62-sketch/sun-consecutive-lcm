# Local arithmetic at length sixteen

Scott Patterson with OpenAI Codex. Research material, 29 December 2026.

See STATUS.md and build.tsv for the exact extent of the checked work.
The local problem has 1,220 rows and 2,040 half-open intervals. The
global cyclic sweep is a separate proof obligation. This directory
does not by itself settle the length or the full target.

## Contents

- `needed16.json` selects the intervals required by the coordinating
  sweep, with original row numbers. They must match the corresponding
  declarations in SunBands16.
- `discover.py` uses Python integers as Boolean polynomials. For each
  fixed sum, a set of bits records achievable first moments. A backward
  pass selects one witness for each required moment. The result is saved
  as a compact selector table per original row.
- `render.py` produces modules Sieve16R001 through Sieve16R077. The first
  76 have 16 rows each and the last has four rows. The generated text is
  large, so the archive carries the generators and the SHA-256 hashes of
  the generated modules checked so far.
- `SievePacket`, `SieveDigits`, `SieveWires` and `SieveChoices` define and
  prove the generic packed arithmetic. The public theorem is
  `SunSixteen.Group.sound`. Every positive output bit gives a choice of
  menu entries with exactly the desired mass and first moment.
- `SieveBandData`, `SieveHead` and `SieveIntervals` supply the row format,
  the public predicate for one checked row, and the two-group interval
  calculation. The abstract bridge from checked rows to SunBands uses
  the common progression theory, separately compiled. Only modules
  marked passed in build.tsv are included or requested on replay.

## Generate and verify the Lean sources

In the unpacked `smallreview/k16` directory run

```sh
./regenerate.sh
```

The command reconstructs the selector tables and all 77 bulk modules,
checks each generated SHA-256 digest, and checks the source hashes of
all modules marked passed in build.tsv. It places the sources in this
directory. No Lean compilation is performed. An alternative source TSV
and destination directory may be supplied as the first two arguments.
Existing files with differing contents are preserved, and the command
will report a conflict. If a locally retained compressed row directory
from `discover.py` is available, `SIEVE16_ROWS` can point to it to skip
discovery. The resulting Lean source hashes are checked in either case.

## Replay

Use Python 3.10 or newer, Bash, sha256sum and Lean 4.33.1. No Python
optimization flags. From this directory, in an environment with Lean
available on PATH, run

```sh
./kernel.sh
```

This uses the source table at
`../../snapshot/research/sun-lcm/small/replay16/k16.tsv` and creates an
empty local directory called `replay`. An alternative source table path
and a fresh build directory may be supplied as the first and second
arguments. When the build list includes the bridge, ensure the directory
containing the compiled SunBands16, SunRasterStep and all dependent
modules is on LEAN_PATH with the corresponding mathlib. The early
packet checks and generic packed arithmetic use Lean core only.

To regenerate all data without compilation, use a fresh scratch directory
and an absolute SRC path to this directory, then run

```sh
tsv="$SRC/../../snapshot/research/sun-lcm/small/replay16/k16.tsv"
python3 -B "$SRC/discover.py" "$tsv" rows
python3 -B "$SRC/render.py" "$tsv" rows .
```

To render just one batch after discovery append its number twice, for
example `1 1`, to the last command. The compressed row files are
intermediate data. The canonical hash is over the resulting Lean text.
The proof does not assume that the Python discovery pass is correct.
To compare all data hashes and the exact row predicates, use

```sh
sha256sum --check "$SRC/regenerated.sha256"
python3 -B "$SRC/audit.py" "$tsv" rows "$SRC/../../lean/SunBands16.lean" "$SRC/build.tsv"
```

The third argument to audit.py should be adjusted if the accompanying
SunBands16.lean source is in a different directory.

## Independent arithmetic audit

The verifier `crosscheck.py`, originally written in the companion
length-15 review, uses a different representation of the same witness
data. Each binary place of the selected increments and moments is
accumulated with carry propagation across bit planes. It constructs the
unions of translated quotient sets without reading the proposed panels.
It also checks the reflected guard and merges all interval copies around
the common period. From the scratch directory after data generation use

```sh
python3 -B "$SRC/crosscheck.py" "$tsv" "$SRC/needed16.json" rows
```

This audit is independent of the packed arithmetic checks in Lean.
It reuses the same selected witnesses. Its output is in crosscheck.log.

## Arithmetic method

The total slope S of a row is split as

```
S = sum of baselines + t + q h.
```

A low site contributes its baseline plus an increment x. A high site
contributes its baseline plus q x. The first moments of the increments
are measured separately in these normalized units. If W is the baseline
first moment and the normalized low and high first moments are a and b,
the resulting first moment is W + a + q b. A panel groups remainders r
with a common translation list J. For every j in J, each q j + r must
be present in the low support. Every requested quotient must be in
the union of the high support translated by the members of J. Checking
that the panel masks cover all remainders proves all the requested
intervals at once.

In either group, the selected witness at a required moment uses one
entry at each active site. Its menu index is written in binary. One
large natural number per binary column stores a bit for each moment.
A splitting network moves bit j to offset 20j. Multiplying these
separated bits by 2²⁰−1 gives masks of full twenty-bit fields. A binary
multiplexer uses the masks to choose actual legal increments in parallel.
A missing menu leaf means a zero increment and therefore the separately
verified baseline coefficient.

For any group there are at most sixteen sites, each with index at most
15 and increment at most 4,095. Even the larger of the two possible
arithmetic totals in a field is at most 16 × 15 × 4,095 = 982,800,
strictly below 2²⁰. The proof establishes fieldwise addition and scalar
multiplication without carries. A constant field word checks the total.
A consecutive counter checks the moment. Only demanded positive bits
need witnesses, and the mask wiring theorem ensures every one is tested.

The row predicate also checks the length, the slope, the period relation
and all divisibilities, including the prime-power guards for the residue
modulo 2,520. Distinctness of active sites across both groups is checked.
Rows can be checked in any batch order. Separate public declarations
hide the raw data behind the proposition `SunSixteen.Verified`.
