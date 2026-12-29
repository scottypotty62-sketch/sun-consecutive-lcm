# Large-length review

29 December 2026, 15:27 UTC.

## Ordinary proof and arithmetic

I found no fatal error in the large-length argument (k ≥ 50) on independent review. REPORT.md covers the ordinary proof and clarifies the parity issue in placing the power of two. The checks used the manuscript and two pinned raw JSON files. The fresh Python search and the separate C++/GMP replay both passed all 20,230 schedules. All cyclic rows, finite ratio rows, dyadic rows and uniform base inequalities passed. The two scalar implementations share the mathematical specification and the same raw tables. They do not give independent sources for those data. Each needed property of the data is subsequently tested.

## Lean

**SunLong.exact_large is proved for every k ≥ 4096.** The formal proof gives the exact lower endpoint for the set of all sums, including those below the factorial. The main endpoint theorem and the block construction report only the ordinary foundational axioms propext, Classical.choice and Quot.sound. The Lean files here use the main project's companion theorems, including the lower endpoint, reduction, selection and assignment of prime maxima. The main project modules must also be available to build from source.

The key alternative arguments are an eight-step integer ladder (Section 8 of REPORT.md), and a single fixed region for every pair, avoiding separate interior and transition steps (LONG.md). The latter also uses a common factorial for every correction site, and omits the dyadic rounding of the starting cap.

**SunMid.exact_mid is proved for every 301 ≤ k < 4096.** The theorem depends only on propext, Classical.choice and Quot.sound. The proof checks thirteen bands, simultaneously covering every scale and target. Six short ratio lists and the companion cyclic row 25 suffice. The exact interval proof is described in MIDDLE.md. A separate Python check of the stored inputs passed for all 3,795 lengths, including five paths per endpoint. The original manuscript arithmetic and this interval variant use different schedules.


## Finite work

SunTail.finish now proves the finite bridge, including the disjoint choices of sites, the nested and transition inequalities and the exact reserve layout. It reports only propext, Classical.choice and Quot.sound. The Step condition explicitly requires f = 2 on nested actions, matching all the generated paths. This condition was added after reviewing the earlier draft of the finite interface.

The seven directory supplies new path data and two Python checks for 50–300. The resulting 79,000 steps pass a separate arithmetic replay. The companion Lean checks for specific rows and numerical data belong to the central project. For lengths 50–300 this directory's bridge alone is conditional on the stated rank and scalar hypotheses. The short-length supplement below has a separate and narrower purpose.

The original full search also passed again after fixing a diagnostic-only loop in schedules.py for intentionally weakened tables with no admissible choice at the precision cutoff. The original uncompressed path bytes are unchanged.

## Short-length divisor grids

The supplement in profiles_note.md covers one component of the shorter schedules. The kernel has verified SunProfile.cert18 through SunProfile.cert34. The 42 grids included so far certify rational rounding to actual divisors over every requested binary interval. These statements are independent of the scale and scheduling arguments that use them. The companion project supplies those steps and proves compatibility at each site. See profile_order.txt for the exact build order. The extra modules at the end of this list address the geometric placement problem.
