# Self-contained check of the earlier lengths 3 through 9

Zhi-Wei Sun’s [question](https://mathoverflow.net/questions/507228) asks about the sums of k positive integers whose least common multiple is the product of some k consecutive positive integers. These seven cases were known. This file gives a separate replay for completeness.

## Minimum and initial interval

Let \(Q_p=p^{v_p(k!)}\) for each prime at most k. Every consecutive product \(W=\prod_{i=0}^{k-1}(r+i)\) is divisible by \(k!\), by the binomial coefficient formula. Assign each \(Q_p\) to a summand divisible by it. Each assigned product divides its summand, by coprimality, and is at least one plus the sum of its individual excesses \(Q_p-1\). Thus the minimum is at least
\[
N(k)=k+\sum_{p\le k}(Q_p-1).
\]
The prime powers padded by ones attain this with \(r=1\).

We recall the factorial interval argument from the project proof attributed to dzako. For \(j=1,\ldots,k\), put \(P_j=k!/j!\), and put \(h_j=Q_{j+1}\) when \(j+1\le k\) is prime, and 1 otherwise. At slot j use either \(h_j\) or \(aP_j\) with \(1\le a\le j\). All choices divide \(k!\) and contain the required factor \(h_j\). Slots strictly after j cover at least \(P_j\) consecutive sums beginning at their minimum, by descending induction from the empty suffix. Adding slot j gives translated intervals that meet or touch because successive choices differ by at most \(P_j\). Their union contains at least \(P_j+jP_j-h_j\ge P_{j-1}\) consecutive sums from the new minimum. Consequently every integer from \(N(k)\) through \(k!\) is covered.

## Periodic multipliers

Fix a start class \(r\equiv R\pmod P\), a site \(0\le i<k\), and positive integers
\[
A_i=i!(k-1-i)!,\qquad u_i=\gcd(P,R+i).
\]
The product \(W_i=W/(r+i)\) is divisible by \(A_i\), by applying the factorial argument to the two adjacent segments. It is also divisible by \(\prod_{j\ne i}u_j\), since \(u_j\mid r+j\). Hence every divisor of
\[
F_i=\operatorname{lcm}\left(A_i,\prod_{j\ne i}u_j\right)
\]
is a legal multiplier in the sense that multiplying \(r+i\) by it gives a divisor of W. At lengths 8 and 9 we use just the divisors of \(A_i\).

For each prime \(p<k\), impose the additional requirement \(p^{v_p(A_i)}\mid c_i\) at **every** index maximizing \(v_p(u_i)\). This includes any index maximizing \(v_p(r+i)\), since the valuations of \(u_i\) are obtained by truncation at \(v_p(P)\). At such a true maximizer,
\[
v_p(W_i)=\sum_{j\ne i}v_p(r+j)
  \le \sum_{j\ne i}v_p(|j-i|)=v_p(A_i).
\]
Here \(p^{v_p(r+j)}\) divides both \(r+j\) and \(r+i\). Thus \(c_i(r+i)\) has the full p-part of W. Every prime at least k occurs at most once in the block and is automatically covered. All our tuples therefore have the required least common multiple W.

## Checking complete progressions

For a choice of multipliers let \(S=\sum c_i\) and \(Z=\sum i c_i\). A target n with
\[
n\equiv RS+Z\pmod{PS},\qquad n\ge(k-1)S
\]
is attained by taking \(r=(n-Z)/S\), which is a positive integer because \(Z<(k-1)S\). For each row below use all slopes S dividing C with \(k\le S\le S_{\max}\), except for the final two rows where only \(S=C\) is used.

| k | N(k) | P | C | Maximum slope | Tail begins | Period PC |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 6 | 12 | 120 | 10 | 20 | 1,440 |
| 4 | 13 | 12 | 72 | 18 | 54 | 864 |
| 5 | 18 | 12 | 240 | 24 | 96 | 2,880 |
| 6 | 33 | 60 | 60 | 60 | 300 | 3,600 |
| 7 | 40 | 60 | 120 | 120 | 720 | 7,200 |
| 8 | 153 | 120 | 720 | 720 | 5,040 | 86,400 |
| 9 | 226 | 60 | 1,575 | 1,575 | 12,600 | 94,500 |

The script starts with moment zero at multiplier sum zero. At each site i and each permissible multiplier x, the new sum increases by x and the moment by ix. The program implements this recurrence by shifting bits, with one bit per attainable moment. Each update retains actual witnesses by induction on the number of sites used. Bounds from the minimum and maximum remaining choices discard some partial sums. Rows with identical choices at every site reuse the same computed sets.

For every resulting pair \((S,Z)\) at an allowed slope, the program marks the class \(RS+Z\) modulo \(PS\), including all its translates modulo \(PC\). Every residue is marked. The table gives the common threshold \((k-1)S_{\max}\). Only the first two rows start above the factorial. The program checks sums 6 through 19 directly with divisors of 6 and 24, and sums 13 through 53 directly with divisors of 24, recomputing the least common multiple of the candidate summands. This completes every interval in the table. The script also checks \(N(k)\le 2^k-2\).

## Attribution

The minimum and cases 3 through 7 are due in the Left to Solve project to [Yizhi Jiao](https://github.com/lefttosolve2/open-math-agents/pull/130710). The [dzako archive](https://github.com/lefttosolve2/open-math-agents/pull/299883) includes the factorial interval argument and the slope and modulus choices reused here for lengths 8 and 9. Related valuation and progression arguments appear in [xup5](https://github.com/lefttosolve2/open-math-agents/pull/230227), [yxchen-leo](https://github.com/lefttosolve2/open-math-agents/pull/303083) and [para1lel](https://github.com/lefttosolve2/open-math-agents/pull/318012). This independent computation makes no claim of priority for these results.
