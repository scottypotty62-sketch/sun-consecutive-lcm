# Length fifteen Sieve status

Updated 17:04 UTC, 29 December 2026.

The Python search generated all 502 requested row packets, including source row 486. Lean has accepted 502 of 502 local rows in this copy. The row identifiers refer to the original TSV. See verified.tsv for the checked modules and hashes. The supplementary README explains the separate logical bridge and the final join.

The independent binary-plane replay verified all candidate local supports and the entire common period. See logs/crosscheck.log.

The Lean arithmetic bridge SunFifteen.band has also passed. The bridge converts Verified packets into the short-interval obligations in SunCover15.

The 126 row modules used 101.9 CPU minutes in this run. The sum of individual wall times was 151.3 minutes and the highest resident set of any one row module was 898 MiB. These measurements exclude packet generation, shared dependencies, bridge and final join. The tests used two concurrent queues on a shared machine.

Lean has checked the final theorem SunFifteen.cover of type SunRows.Cover 15 without local hypotheses. The axiom report appears in logs/Sieve15Final.log.
