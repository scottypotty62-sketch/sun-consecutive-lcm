# Independent checks of the finite lengths

These programs recheck the arithmetic behind the LCM half-line for lengths 3 through 22. They use the period and search choices of the main verification directory. They do not read that directory's logs or trust its coverage output. The independent checks still rely on the same mathematical progression argument and on the supplied finite data. They are computational checks, without formal Lean verification.

## Running the checks

Keep this directory next to the original `small` directory. Run from here on Linux using Bash, Python 3.10 or later with assertions enabled, a C++17 compiler with 128-bit integers and the GMP C++ development library.

```bash
bash run.sh ../small
```

A complete run is CPU intensive. For a shorter check, choose one or more named parts or individual lengths.

```bash
bash run.sh ../small prefix early 14
bash run.sh ../small 21
```

The driver uses a temporary working directory and keeps the inputs intact. A successful replay exits with status zero. The `prefix` check uses the raw data of every length from 10 through 22, including the five shards at 21. The `early` check covers both the initial sums and the tails for 3 through 9. Individual numerical targets 10 through 22 check the corresponding tails.

## Mathematical basis

Write \(W=\prod_{i=0}^{k-1}(r+i)\), \(W_i=W/(r+i)\), \(A_i=i!(k-1-i)!\). The two neighboring blocks show \(A_i\mid W_i\). If \(r+i\) maximizes the valuation of a prime \(p<k\) in this block, then
\[
 v_p(W_i)=v_p(A_i).
\]
Indeed \(v_p(r+j)\le v_p(j-i)\) for every \(j\ne i\), proving one inequality. Divisibility supplies the other. Thus if each \(c_i\mid W_i\) includes the full \(p\)-part of \(A_i\) whenever \(i\) maximizes that valuation, then \(x_i=c_i(r+i)\) have LCM \(W\). Primes at least \(k\) occur at most once and need no extra condition.

For starts \(r\equiv R\pmod P\) and fixed coefficients, put \(S=\sum c_i\), \(T=\sum i c_i\). These coefficients cover all \(n\ge(k-1)S\) in class \(RS+T\pmod{PS}\), since \(r=(n-T)/S>0\). Reversing the coefficients preserves validity at reflected starts and negates the residue class. Lifting from period \(PS\) to a common multiple gives a finite coverage problem.

The minimum is \(N=k+\sum_{p\le k}(p^{v_p(k!)}-1)\), summed over primes. Every admissible LCM is divisible by \(k!\). Assign each full prime power to one summand containing it, and use \(ab\ge 1+(a-1)+(b-1)\) for positive integers. Taking the indicated prime powers and filling the other slots by ones gives equality.

## Separate calculations

- **Initial intervals.** For each of the \(k-\pi(k)\) free positions, add an arbitrary divisor of \(k!\) instead of 1. Given an interval of attainable increments \([0,A]\), a divisor \(d\) adds the interval \([d-1,d-1+A]\). Scanning these translates in order and retaining the connected interval starting at zero suffices for lengths 7 through 22. For 3 through 6 the checker also computes reachable pairs of LCM and sum directly for small consecutive products. Every length checks \(N\le 2^k-2\).
- **Lengths 3–9.** The start moduli and slopes come from the small-length construction. A different universal cap is used. For each site take the gcd of \(\prod_{j\ne i}(R+tP+j)\) over \(t=1,\ldots,k\). This gcd divides the polynomial at every integer argument, since its degree is \(k-1\) and its \(k\)-th finite difference vanishes. For each prime below \(k\), compare valuations truncated at the first prime power above \(k\). At most one site attains that truncation, so the maximizers are unchanged. Enumerating the finite period records every possible maximizing site. A Boolean sumset calculation gives all required moments directly.
- **Lengths 10 and 11.** The outer positions with \(7\mid A_i\) must carry a factor of 7 under the divisibility test, since \(P=60\) is coprime to 7. Normalize the outer increments by 7 and compute their moments by total. Enumerate all increments on the four or three remaining positions. Join to the matching outer total, grouping offsets by residue modulo 7. This proof uses neither the original witness generator nor its output.
- **Lengths 12 and 13.** The split heuristic at 12 and the plan at 13 are retained. The checker builds conditional moment sets with GMP integers, without a witness search or traceback. For the join, every attained lower moment adds a translate of the corresponding upper moment set, grouped by residue modulo the scale ratio. At 13, site 6 is treated separately and all other increments carry a factor of 7. Each resulting residue and its translates are marked in a bitset indexed by the representative \(\min(z,L-z)\) of the reflection orbit modulo the common period \(L\).
- **Lengths 14–22.** Every raw table row is read. For each prime \(p<k\), write \(H\) for the largest power of \(p\) at most \(k\). The checker tries the starts modulo \(H\) directly, including all selected lifts at lengths 21 and 22. Any maximizing site is a multiple of \(H\), since a block of length \(k\) contains at least one such multiple. Baselines include the required prime powers. The code lists their multiples dividing \(A_i\), computes first moments recursively by remaining sum, and uses the row's scale factors to combine the groups. For groups with relative scale \(q\), separate the finer moments by residue modulo \(q\), add the coarser moments to each quotient set, then intersect these sets. Each surviving quotient certifies a complete block of \(q\) consecutive moments. With three groups apply the same operation twice.
- **Coverage.** The interval checker emits half-open intervals grouped by their actual strides. The Python sweep chooses a period chain independently. At each step it lifts the remaining gaps, then advances a cursor through these gaps using the covered intervals of each newly available stride. A floating-point ranking affects only the order. All endpoints and membership tests use exact integers. Success requires that no gap remains.
