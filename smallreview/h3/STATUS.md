# Length 12 verification status

29 December 2026, 14:29 UTC

All listed modules passed. The final output was

```
'SunTwelve.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The build manifest records 41 of 41 modules as passed.
These took 1357.60 seconds in total across separate local runs
with peak RSS 1,947,804 KiB. Running times depend on shared machine load.
The recorded Lean version was 4.33.1. Each command used `lean -j1` and
the two options in `kernel.sh`. No timing values are claims about the
speed of a clean build on other systems.

The C++ discovery and separate Python replay both covered all 19,800,000
residues. They suggest witness data. The Lean kernel checks the supplied
data directly, independent of the search and reconstruction code.
