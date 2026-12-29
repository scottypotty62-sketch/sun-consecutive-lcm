# Regenerating numerical data

All commands below start at the root of an extracted copy. These scripts need ordinary Python 3.11 or later with assertions enabled. Regenerate to a scratch directory. Source checksums describe the unmodified extraction.

## Lengths 50 through 300

The schedule generator and independent arithmetic checks are in largereview/seven. The separate seven-row Lean certificate generator and reports are in smallreview/cycle. The script below connects the two. It reads only the path data and row parameters, recovers the required capacities at each exterior rank, checks all five paths, packs the row numbers as hexadecimal digits and builds Lean records.

~~~sh
python3 newcert/sheets.py
for f in regenerated/SunGroup*.lean
do
  cmp "$f" "lean/$(basename "$f")" || exit 1
done
~~~

The comparison is byte-for-byte. The correctness argument is in SunSheet.lean and its dependencies. A successful build checks the inputs again inside Lean. See proofs/03_fifty.md.

## Adaptive starts at lengths 23 through 32

The new script independently searches for small binary decision trees. It reads the slope and scale parameters from the frozen article's integer/plans.py as literal data. For each possible index of the largest initial payment, the tree branches on divisibility by an explicit prime power. A leaf either keeps the block or certifies a new anchor after changing the slope. State invariants and both branches of each test are handled by SunCell and SunJump. A generated record does not prove any unverified layout obligation.

~~~sh
python3 newcert/adaptive.py > regenerated-modules.txt
~~~

The output includes prospective data for all ten lengths. Only source files with completed individual kernel checks are included under lean/. To compare these files without assuming that all checks are finished, use the following.

~~~sh
while read -r module
do
  if test -f "lean/$module.lean"
  then
    cmp "regenerated/$module.lean" "lean/$module.lean" || exit 1
  fi
done < regenerated-modules.txt
~~~

The uncompressed replay and the separate programs under midreview/ check the ordinary argument. They share the original slope choices. The compressed certificate changes the choice of rescaling on some inputs and can omit a scale that was used in the original proof. Both searches must be assessed on their own terms.

## Shorter adaptive starts

The generators below use far fewer leaves than scanning individual targets. The length-22 generator uses only 22 of the 27 available scales. The length-21 generator also permits a move of multiplier one in which the tie rule is changed. It separates the keep case from that move and can check subtrees independently.

~~~sh
python3 newcert/twentytwo.py
python3 newcert/twentyone.py
~~~

For checked scope consult TRACKER.md and the source and logs in lean/. The existence of input data by itself proves no claim about a length. These are alternative proof attempts for the main question, with no requirement of furnishing the H3 witness in its prescribed form.

## Two-variable grids at length 14

The source table is in snapshot/research/sun-lcm/small/replay14-15. The independent, reduced 147-row choice appears in newcert/raster/short14, including rows with an empty output list. The file k14.json.gz includes the suggested supports. To reconstruct it from scratch, or simply to regenerate the Lean arithmetic statements from it, run the first or second command below. The first command requires several minutes and uses the original Python helper definitions for capacities, menus and moments. It does not use any Lean data.

~~~sh
python3 newcert/raster/derive.py
python3 newcert/raster/render.py regenerated 14
~~~

The filename Raster14R001 corresponds to row 1, with a separate low and high support. These checks prove only the displayed subwords. SunRasterSound decodes such a bit. SunRasterStep converts two choices with valid, disjoint menus to coefficients. SunPanels assembles translated high words for common sets of low remainders. The selected global walk uses only 129 of the rows. Its required moment intervals are listed at newcert/raster/needed14.json. SunBands.cover14 states all local premises explicitly.

## Shorter lengths

The scripts nineteen.py, twenty.py, twentyone.py and twentytwo.py materialize alternative adaptive certificate inputs. Each accepts --output followed by a scratch path. Check the tracker for which certificates have passed in full. A generated tree alone does not establish the layout obligations. For length 19, opts19.json gives the provisional list of tuples (numerator, denominator, maximum owner count, mass percentage, twice the share percentage). The slope is 1,610,612,736 times the numerator divided by the denominator. In plan19.json the columns are job identifier, slope, numerator, maximum owner count and the two percentages.

For 14, run python3 newcert/raster/derive.py from the root to reconstruct the compressed supports in k14.json.gz. The program uses the original replay14-15 computations to choose subsets and checks equality of the records. The render.py and connect.py scripts in the same directory take an output directory and length, for example python3 newcert/raster/render.py regenerated 14. These emit separate grid checks and connectors. Connectors prove exactly the claims that the smaller global sweep consumes. A new grouped.py script can consolidate connectors into batches for larger lengths.

For 16, run python3 select_bands.py 16 and python3 gen_bands.py 16 inside a scratch copy of newcert/sixteen. These scripts select and name intervals. Selection alone proves neither local attainability nor the global cover in Lean.

## Adaptive trees for 17 and 18

From an extracted scratch copy, run each command with a new empty output path.

~~~sh
python3 newcert/seventeen.py --output regenerated17
python3 newcert/eighteen.py --output regenerated18
~~~

The files opts17_360.json and opts17_180.json correspond to A and B. Their starting slopes are 360 and 180 times 2^17. The starting slope for opts18.json is 24 times 2^24. Each option (m,d,P,l,q,D) rescales the starting slope by m/d. The plan records the job index, rescaled slope, m,P,l,q,D. The length 17 plan includes an additional zero field. Different branches can use the same job. Regeneration constructs inputs only. The terminal layout proofs and the Lean checks of the tree and its connection to the layouts are separate obligations.
