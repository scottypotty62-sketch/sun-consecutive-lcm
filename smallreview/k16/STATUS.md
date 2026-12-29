# Length 16 local verification

29 December 2026, 17:22 UTC

The Python arithmetic pass generated all 1,220 selected rows, with
26,895 panels, 7,796,125 low and 9,966,217 high positive bits.
The regeneration audit matched the row identifiers, slope, starting
residue and all endpoint pairs against SunBands16.lean. SHA-256 hashes
for all 77 regenerated data modules are in regenerated.sha256.
A separate arithmetic audit decoded all 17,762,342 selected group
moments without using the panel data. Its independent sweep covered
every residue at period 522,547,200,000. See crosscheck.log.
Only the modules marked passed in build.tsv have been checked by Lean.

The kernel has checked 1,220 of 1,220 local packets, for
2,040 of 2,040 intervals. This covers
77 of 77 batches. Each row passed
`decide +kernel` on its full local Boolean certificate.

The packed arithmetic proof passed. Its axiom report was

```
'SunSixteen.Group.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The bridge to SunBands passed. Its axiom report was

```
'SunSixteen.band' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The final local row assembly passed.

The 86 successful module builds listed in build.tsv took
14,590.11 cumulative seconds across separate runs,
with peak RSS 2,048,320 KiB. These timings include
machine contention. They do not predict a clean build elsewhere.
The global period sweep is a separate step.
