# A separate arithmetic verification at length 13

For [Zhi-Wei Sun’s LCM questions](https://mathoverflow.net/questions/507228), this is a computer-assisted argument for the fixed length 13. It concerns the two LCM questions only. It does not settle the assertion for arbitrary k.

## Replay

From this directory, run `sh run.sh`. This builds the C++ checker, runs a Python calculation for the finite initial interval, then checks the full period for the infinite tail. There are no external data downloads or package dependencies. The scripts replace their own logs and build a binary in this directory.

Tested on Linux with GCC 14.2 and Python 3.12. The build needs C++17, a compiler with unsigned 128-bit integers, the POSIX resource-usage header, and Python 3.9 or newer. The entire check runs on one CPU. Allow 450 MB of memory and several minutes. The reference run took 8 minutes, peaked at about 205 MiB and checked 617437196 concrete progressions against all 1555200000 residues. All 359 per-row gains agree with the separate search. No large witness files are generated.

## What to inspect

* [proof.md](proof.md) proves that every accepted progression is valid at all relevant sums.
* [prefix13.py](prefix13.py) checks the sorted divisor gaps for the seven freely chosen positions.
* [plan.tsv](plan.tsv) gives a deterministic list of search parameters. The six columns are S, R, q, the bit mask indicating the unscaled positions, the cap on unscaled increments, and the number of fresh residues found in an earlier calculation. Bit i denotes position i. Position 6 is handled separately.
* [cover13.cpp](cover13.cpp) starts with the arithmetic verifier in `Auditor`. Only this part of the program can mark residues as covered. The rest is a dynamic program to reconstruct candidate multipliers. Each successful candidate, including each reflected one, must pass every arithmetic test before any residue is marked. The last input column is printed only for comparison. It has no effect on verification.
* [logs/run.log](logs/run.log) records progress after each row of the search plan. The final acceptance check reads every one of the 1555200000 bits of the coverage array.

This code implements the same search parameters as a separate discovery program, using its own arithmetic, table representation, traceback and coverage check. It uses no Lean or other proof assistant. The calculations rest on explicit arithmetic conditions for every accepted progression. A finite number of direct LCM tests alone would not suffice for the infinite tail.
