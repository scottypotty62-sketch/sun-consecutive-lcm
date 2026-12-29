# Length 13 verification status

29 December 2026, 17:26 UTC

All listed modules passed. The final output was

```
'SunThirteen.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The separate period bounds passed as well.

```
'SunCutoff.period_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SunPeriod13.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The build manifest records 100 of 100 modules as passed.
These took 2565.16 seconds in total across separate local runs
with peak RSS 2,013,204 KiB. Running times depend on shared machine load.
The recorded Lean version was 4.33.1. Each command used `lean -j1` and
the two options in `kernel.sh`. No timing values are claims about the
speed of a clean build on other systems.

The C++ discovery and separate Python replay both covered all 81,259,200
residues. They suggest witness data. The Lean kernel checks the supplied
data directly, independent of the search and reconstruction code.
