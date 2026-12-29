# Arithmetic coverage by length

Snapshot dated 29 December 2026 at 13:42 UTC. Pass means an independent arithmetic replay covers every common-period residue. Bounds below the tail are checked by the factorial digit argument and the early direct checks. Grid and join counts refer to this replay. A grid can yield several joins of complementary normalized sums.

| k | Minimum | Period | Method | Size | Status |
|---:|---:|---:|---|---|---|
| 3 | 6 | 1,440 | Extended caps | 12 starts | Pass |
| 4 | 13 | 864 | Extended caps | 12 starts | Pass |
| 5 | 18 | 2,880 | Extended caps | 12 starts | Pass |
| 6 | 33 | 3,600 | Extended caps | 60 starts | Pass |
| 7 | 40 | 7,200 | Extended caps | 60 starts | Pass |
| 8 | 153 | 86,400 | Factorial caps | 120 starts | Pass |
| 9 | 226 | 94,500 | Factorial caps | 60 starts | Pass |
| 10 | 375 | 453,600 | Four central sites | 19 grids, 10,589 joins | Pass |
| 11 | 386 | 1,944,000 | Three central sites | 18 grids, 11,298 joins | Pass |
| 12 | 1,317 | 129,600,000 | Five slopes | 359 grids, 3,855 joins | Pass |
| 13 | 1,330 | 1,555,200,000 | Separate center | 359 grids, 24,887 joins | Pass |
| 14 | 2,397 | 5,443,200,000 | Two scales | 172 rows | Pass |
| 15 | 2,984 | 25,401,600,000 | Two scales | 521 rows | Pass |
| 16 | 33,705 | 522,547,200,000 | Two scales | 1,402 rows | Pass |
| 17 | 33,722 | 8,230,118,400,000 | Two scales | 2,825 rows | Pass |
| 18 | 72,323 | 73,766,246,400,000 | Two scales | 1,240 rows | Pass |
| 19 | 72,342 | 7,302,858,393,600,000 | Two scales | 3,781 rows | Pass |
| 20 | 269,451 | 73,007,837,179,200,000 | Two scales | 17,784 rows | Pass |
| 21 | 282,868 | 730,048,140,803,520,000 | Three scales | 60,526 rows | Pass |
| 22 | 545,123 | 8,030,501,557,182,720,000 | Three scales | 8,525 rows | Pass |

## Interval checks

Starts count distinct start representatives within each row, with repetitions across rows retained. A stride equals the start modulus times the slope. Limit is the maximum number of retained moment intervals per input row before repeating at each supported start and adding reflected intervals. Merged counts the resulting intervals after merging within each stride. Lifts includes the initial period. Times include local reconstruction and the covering step when completed.

| k | Starts | Max slope | Slopes | Strides | Limit | Merged | Lifts | CPU s |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 | 172 | 6,480,000 | 6 | 6 | All | 9,972 | 3 | 2.63 |
| 15 | 521 | 30,240,000 | 39 | 39 | All | 205,778 | 2 | 22.25 |
| 16 | 1,402 | 207,360,000 | 40 | 40 | All | 311,391 | 3 | 57.91 |
| 17 | 2,825 | 1,632,960,000 | 91 | 91 | All | 688,352 | 5 | 107.30 |
| 18 | 1,240 | 14,636,160,000 | 91 | 91 | All | 81,689 | 6 | 87.22 |
| 19 | 3,781 | 131,725,440,000 | 240 | 252 | All | 859,837 | 7 | 141.87 |
| 20 | 17,784 | 1,316,880,180,000 | 195 | 195 | Selected | 234,117 | 7 | 715.49 |
| 21 | 60,787 | 13,168,256,508,000 | 435 | 435 | 2 | 219,312 | 8 | 1202.72 |
| 22 | 20,060 | 144,850,316,688,000 | 179 | 179 | 2 | 49,883 | 8 | 50.02 |

The evidence directory contains the underlying counts and final uncovered sizes. Input checksums are relative to the project root ending in `research/sun-lcm`.

## Smaller covers replayed separately

For each length below, only the listed number of rows and positive moment intervals is needed in the selected cover. Start masks and reflected copies are still available. Minimality is unknown. At 20 this is the principal replay.

| k | Input rows | Used rows | Omitted rows | Retained intervals |
|---:|---:|---:|---:|---:|
| 14 | 172 | 147 | 25 | 1,329 |
| 15 | 521 | 507 | 14 | 8,857 |
| 16 | 1,402 | 1,260 | 142 | 18,900 |
| 17 | 2,825 | 2,619 | 206 | 47,526 |
| 18 | 1,240 | 1,097 | 143 | 4,900 |
| 19 | 3,781 | 2,875 | 906 | 36,747 |
| 20 | 17,784 | 17,027 | 757 | 125,444 |
| 22 | 8,525 | 8,290 | 235 | 9,335 |
