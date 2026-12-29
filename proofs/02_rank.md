# Why enough end positions survive

This companion to Section 7 gives the argument of SunRank.enough. It applies to the finite schedule construction with explicit arithmetic tests. It does not presuppose that these tests pass. Throughout, $M=(k-1)!$.

Choose one index $J(p)$ of maximum $p$-adic valuation in the block $r,\ldots,r+k-1$ for each prime $p<k$. Count each occupied index just once, even if it belongs to several primes. Write $\pi$ for the number of these primes, excluding $k$ even if $k$ is prime. Let $I$ be the first or last $L$ positions with $2L\le k$. Let $b$ be the number of occupied positions in $I$, and let $S$ consist of its $L-b$ free positions. Put
\[
 W_i=\prod_{h\ne i}(r+h),\qquad D_i=\gcd(M,W_i),\qquad d_i=M/D_i.
\]
For any $j\ge0$ with $j+\pi<L$, we want more than $j$ free sites whose $D_i$ is at least a specified $D$. There are two options.

1. Every site in the end has capacity at least $(L-1)!(k-L)!$, by the factorial cap and symmetry of the binomial coefficients.
2. Define
\[
 E=\prod_{p<k}p^{v_p\left(\left\lfloor\frac{L-1}{p^{v_p(k)}}\right\rfloor!\right)}
\]
over primes. It suffices to have an integer $t\ge k$ with $E\le t^{L-\pi-j}$ and $Dt\le M$.

To see why the second test works, $kM$ divides the whole product. Thus $v_p(d_i)$ is at most the positive part of $v_p(r+i)-v_p(k)$. Fix $p$ and take a local maximizing index $u$ in $I$, choosing $J(p)$ when possible. For $i\ne u$ the power $p^{v_p(r+i)}$ divides $|i-u|$. For distances from one through $a$, the sum of the positive parts of $v_p(d)-v_p(k)$ equals $v_p(\lfloor a/p^{v_p(k)}\rfloor!)$, by retaining only the multiples of $p^{v_p(k)}$ and dividing each by this power. Apply this to the distances on both sides of $u$. Since their lengths sum to $L-1$, factorial divisibility bounds the total contribution by the exponent used in $E$.

If $u=J(p)$ then $u$ is unavailable and has no cost. Otherwise the valuation at $u$ costs at most one extra factor $k$, by comparing with the distinct index $J(p)$ and using their distance. At least $b$ primes have an owner in $I$. Multiplying the bounds over all primes gives
\[
 \prod_{i\in S}d_i\le E k^{\pi-b}\le t^{L-b-j}.
\]
If at most $j$ sites reached $D$, at least $L-b-j>0$ sites would have $d_i>t$, a contradiction. The proof allows the two options to be chosen independently at each rank.

## Lean map

SunRankStart keeps the maximizing indices and proves the common modulus on free sites. SunStrip counts the contribution from multiples of $p^{v_p(k)}$. SunLose bounds single losses. SunRankBand handles both sides of a maximizer. SunRankPrime accounts for an owner outside the interval. SunRankProduct multiplies the estimates and tracks collisions. SunRankCount proves the strict count, and SunRank combines both tests on both ends.
