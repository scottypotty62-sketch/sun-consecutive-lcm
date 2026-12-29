# Independent audit of the large-length construction

Prepared on 29 December 2026 for Scott Patterson with OpenAI Codex. This is an internal adversarial review. It does not establish priority or constitute a human referee report.

## Scope and method

I examined the implication for arbitrary integers $k\ge 50$ and $n\ge k!$ in Sections 5–11b of *The exact range of sums in Sun’s consecutive-product LCM problem*. I used the manuscript source with SHA-256 `da02286652abea07ea206644a0ccb086cf0f8d0ad66e96a2791c7663c402f0fb`. The finite tests below were written from the mathematical statements and the two raw JSON data tables. I did not use the original verifier implementations or their saved results to construct these checks. The raw divisor table is shared. The finite descent paths are new computations. See README.md for the reproducibility details.

My criterion was to prove that the construction can be executed for any admissible input, including extremal placements and ties. Examples alone cannot certify this. The verification of the argument on lengths 3–49 and the interval below the factorial are separate tasks.

## 1. What a valid block must preserve

Write $K=k-1$, $M=K!$, $W=\prod_{i=0}^K(r+i)$, $A_i=i!(K-i)!$ and $D_i=\gcd(M,W/(r+i))$. The product of any $h$ consecutive positive integers is divisible by $h!$, so $A_i\mid D_i$ by taking the segments on either side of $i$. Assign one occurrence of the largest valuation of each prime $p<k$ to its index $i$. For $j\ne i$, $p^{v_p(r+j)}$ divides $j-i$, hence $v_p(W/(r+i))\le v_p(A_i)$. Divisibility gives the reverse inequality. The product of the required prime powers at a site divides $A_i$. If other coefficients divide $D_i$, the resulting $c_i(r+i)$ divide $W$ and their least common multiple contains every prime power in $W$. Primes $p\ge k$ cannot divide two block entries. Ties in a prime maximum cause no loss.

At each unassigned site, after removing that entry, at least $\lfloor k/q\rfloor-1$ multiples of each prime power $q=p^a<k$ remain. Even if this bound is zero, a remaining multiple exists. Otherwise the removed entry was the unique multiple of $q$ and necessarily owned $p$. The same lower bounds hold in $M$. Thus
$$G=\prod_{p^a<k}p^{\max(1,\lfloor k/p^a\rfloor-1)}\mid D_i.$$
With $H=\lfloor k/2\rfloor$, the exponent loss from $M$ at level $q$ is exactly one if $q\le H$ and $q\nmid k$, zero otherwise. This gives $G=M\gcd(k,\Lambda_H)/\Lambda_H$ where $\Lambda_H=\mathrm{lcm}(1,\ldots,H)$. Since $\lfloor(K/2)/q\rfloor\le\max(1,\lfloor k/q\rfloor-1)$ at each level, $\lfloor K/2\rfloor!\mid G$. These facts also explain the direct and alternative formulas checked separately in the two descent programs.

## 2. Choosing the start and bounding its cost

Let $B_*$ be the first power of two strictly above $k$. Put $h=H-1-B_*/32$ and $C=\max(A_h,M/2^{v_2(M)})$. In the range considered $B_*/32$ is integral. Let $S_*$ be the specified multiple of $\mathrm{lcm}(1,\ldots,31)$, assumed at most $M$. Among the 32 fractional parts of $jn/(B_*S_*)$, either two coincide or a gap on the circle is at most $1/32$. Subtract their numerators and take the absolute value. For some $1\le q\le31$, $S=S_*/q$ is integral and $n/S$ is within $B_*/32$ of a multiple of $B_*$. Round $n/S-k/2$ to a nearest integer $r$. We have $n/S\ge k$ and $r\ge1$. A tie may be broken either way.

The indicated multiple has index in $[k/2-B_*/32-1/2,k/2+B_*/32+1/2]$. In particular the lower index is at least $h$. The distance from $K$ is at least $k/2-3/2-B_*/32$, with ceiling at least $h$ for either parity. Because $B_*>k$, all other sites have strictly smaller two-adic valuation. By symmetry and unimodality of the binomial row, this owner costs at most $A_h$. All other assigned coefficients are odd divisors of $M$. They are at most $C$ and the product of all assigned coefficients divides $M$ by disjoint prime sets. At most one assigned coefficient can exceed $\sqrt M$, so the total on assigned sites is at most $C+\pi\lfloor\sqrt M\rfloor$ for $\pi=\#\{p<k\}$.

## 3. Available sites and the rank bound

The two exterior ends of length $L\le 0.39k$ are disjoint. At either end with $b$ assigned sites consider the product of the defects $d_i=M/D_i$ over the other sites. For a prime power $q=p^a<k$ put $u=k\bmod q$. The contribution to $v_p(M)-v_p(W/(r+i))$ at this level is at most one. A positive contribution requires $u>0$, exactly $\lfloor k/q\rfloor$ multiples in the whole block, and $q\mid r+i$. The first multiple then lies at index at least $u$ since a smaller index would give an extra multiple. This applies equally to the reversed block. At the end the possible indices number at most $1+\lfloor(L-1-u)/q\rfloor$ if $u<L$, and zero otherwise.

If the owner of $p$ is in the end, one of these possible indices is assigned whenever the level has a positive contribution. For primes owned outside, all the extra ones across levels together cost at most a factor $k$ for that prime. At least $b$ different primes have their owner in the end. Dropping negative contributions can only increase the bound even though each $v_p(d_i)$ clips the sum at zero. This gives
$$\prod d_i\le E k^{\pi-b},\qquad
 E=\prod_{q=p^a<k,\ 0<k\bmod q<L} p^{\lfloor(L-1-(k\bmod q))/q\rfloor}.$$
At zero-based increasing rank $j<s$, $d_j^{L-b-j}\le E k^{\pi-b}$. Here $L-\pi-j\ge1$. Factoring $L-b-j=(L-\pi-j)+(\pi-b)$ gives the asserted bound with the larger of $k$ and $\lceil E^{1/(L-\pi-j)}\rceil$ as denominator. The other bound uses $A_i\ge M/\binom{K}{L-1}$ at each end. Both apply to any ties.

There are $H$ vertex-disjoint adjacent pairs. Removing the assigned and exterior sites spoils at most $\pi+2s$ of them, permitting $m$ reserved pairs under the stated count. Among the remaining $F\ge k-\pi-2s-2m$ free sites in increasing order, pair ranks $J-1-\ell$ and $F-J+\ell$. Their index distance is at least $F-2J+1+2\ell\ge g+2\ell$. Intervals are nested, and all have $D_i\ge M/\binom K H$. No regular distribution of the free sites is required.

## 4. Approximation and descent

For a ratio list, start with $[1,1+1/X]$. Multiplying a copy of the current interval by $u/v$ and taking the union covers an interval if that ratio does not exceed the current upper endpoint. After multiplying all endpoints by the product $V$ of lower entries, the selected points are subproducts of $UV$ with no relative gap exceeding $1+1/X$. If the upper endpoint has reached two, doubling extends the range by a factor $2^t$. A prefix product of the remaining prime factors of $D/(2^tUV)$ scales the target back into this range. Take the longest prefix $c$ with $cV\le z$. The next prime, if present, is at most $k\le2^t$, and if there is none, $z\le D/U$ gives $z/c\le2^t V$.

For cyclic rows, the mantissas of the odd divisors are checked including the cyclic gap. When $2^b\le z\le2^{b+t}$, choose the preceding mantissa at the current binary exponent or the last mantissa at the previous one. Its original exponent was between $a$ and $b-1$, so the shift lies in $[0,b-a+t]$. The same prefix proof applies to the remaining factors after reserving $2^{b-a+t}F$. The full-prefix upper bound follows from $U\ge F/2^a$. The reciprocal orientation covers $2U\le z\le D/V$ by applying the first test to $(1+1/X)D/z$ and taking the complementary divisor. The exact lower bound for the reciprocal is conservative.

At the correction sites, the baseline has mass at most $3T$ since $(b_j+1)P_j\le3(P_{j+1}-P_j)$. Baseline mass $B_0$ is thus at most $k+3T+C+\pi\lfloor\sqrt M\rfloor\le S/32$. Its moment $B_1$ lies in $[0,KB_0]$. Define $R=S-B_0$, $B=(n-rS)-B_1-\lfloor T/2\rfloor$, and $A=S_*/d$ for $d$ the largest power of two not exceeding $q$. Then $d$ divides $S_*$, $A$ is integral and $(31/32)(16/31)A\le R\le A$. All variables used in the stopping rule are integers. Since $y=n/S-r$ lies within $1/2$ of $k/2$, we have
$$|B/R-k/2|/k\le 1/(2k)+B_0/R+T/(2kR)
\le1/(2k)+1/31+1/(186k)<1/20.$$
Here $0\le y\le k$ and $R\ge(31/32)S\ge93T$.

For current indices $p<q'$ put $\rho=(f-1)A/X$. The exact real increments satisfy $u+v=R-\rho$ and $pu+q'v=B-c\rho$. All coefficients are rational. At exterior steps
$$\frac{0.45k-p}{k-p}\ge\frac6{61},\qquad
v\ge(6/61)R-\rho\ge(3/61-1/60)A>A/32.$$
The bound for $u$ uses the reflected coordinates $k-q',k-p$ and $k-c$; only the inequalities $0\le p<q'\le k$ and the exterior index bounds are needed. At nested steps the incoming center is within one quarter of the width of the midpoint, so both increments are at least $R/4-k\rho/(q'-p)\ge A/8-A/16$. This lower bound does not assume that the next midpoint is inside the current pair.

The targets $1+u,1+v$ are at least $V$ and at most $A$ since $\rho\ge2$. Each actual positive divisor lies below its target with relative deficit at most $1/(X+1)$. The sum of the deficits satisfies $0\le z\le(R-\rho+2)/X\le A/X$. Hence $R'=\rho+z$ lies between $A'/2$ and $A'$, using $f\ge2$, $A'=\lfloor fA/X\rfloor$ and integrality of $R'$. In particular $R'>0$. The new moment differs from $c R'$ by at most $z\max(|p-c|,|q'-c|)$ and $z/(\rho+z)\le 1/f$. This gives the next exterior bound $k/32$, the transition bound $g/4$, or the next nested quarter-width bound, since the current pair lies inside the next interval. On a last nested step using the same midpoint the same argument works. At any stop, $0\le B\le kR$.

If $A\le\lfloor(T-2)/(2k)\rfloor$, then $R<T/b_{m-1}$, so the leading digit is zero. The coefficients $(b_j-a_j)P_j,(1+a_j+e_j)P_j$ are positive divisors of $G$ by the exact allowed radix ranges. Their net mass is $R$ above the baseline. The net moment changes by $Y+\sum a_jP_j$, where $0\le Y\le kR$. Thus $\lfloor T/2\rfloor+B-Y$ is in $[0,T-1]$ using $2kR\le T-2$, including odd $T$. The $a_j$ span that interval. The final mass and moment are $S$ and $n-rS$, and the owner argument in Section 1 gives the required LCM.

## 5. Finite arithmetic for 50 through 4095

For each $k$ use the stated choices $L=\lfloor39k/100\rfloor$, $s=\max(3,\lfloor k/18\rfloor)$, $m=4$, $g=2+[k=53]$, and largest allowed $J$. In the first three radix positions choose the largest divisor of $G/(P_jW_0)$ at most $H$, where $W_0=\mathrm{lcm}(1,\ldots,k-1)$. Use $k-1$ at the final digit. This choice preserves $P_{j+1}W_0\mid G$ before each new digit. Since $2H-1\le k-1$, it implies all required digit divisibilities, including the shortened final range.

The new search uses only the two certificate tables and the scalar inequalities, without any saved choices supplied by the manuscript. For each $k$ the cap starts at one of $S_*,S_*/2,S_*/4,S_*/8,S_*/16$. These exhaust the dyadic divisors associated with the 31 possible multipliers $q$. The center choices are independent of the arithmetic feasibility check, as proved above. The search tests decreasing precision $X$, breaking ties by the upper and then lower requirements. It uses the first eligible choice. It makes no assertion about the global optimality of this rule. A positive path can be verified without any search.

The Python implementation of the exterior test first tests the binomial bound. Otherwise, with $Z=\lfloor M/(AU)\rfloor$, it requires $Z\ge k$ and $Z^{L-\pi-j}\ge E$. A binary-length comparison can certify the second test directly. A second implementation recomputes the stated ceiling roots by integer root extraction and the cap after every step by plain division. The paths file records each choice and its repetition count. The two implementations use closed-form and level-wise formulas for $G$, respectively.

The cyclic checker stores minima and maxima of the occupied buckets of normalized divisor mantissas scaled into $[2^{b-1},2^b)$. It verifies the ratio bound inside each occupied bucket and across successive occupied buckets including wraparound. This certifies every consecutive ratio in a full sort, and would still suffice for the cover if only a subset were retained. For $b\le96$ and $X<2^{20}$ all comparison products are below $2^{117}$. A divisor extended by an input prime factor below $2^{16}$ is below $2^{112}$ before the next cutoff test. These limits are guarded. No floating-point comparisons or signed overflows are used.

## 6. Uniform argument for all k from 4096

Let $\ell=\lfloor\log_2 k\rfloor$ and $X=2^{4(\ell+1)}$. Take $X\le V\le U$ as below with $U^{20}\le2^{7k}$. The number of primes at most $k$ is at most $4k/25$ through 16384 by direct checking from 4096. Above 16384 the primes in $(\lceil k/2\rceil,k]$ divide the central binomial coefficient, are all larger than $2^{13}$, and are thus at most $k/13$ in number. The induction requires $52\lceil k/2\rceil\le27k$, true for $k\ge26$.

For $b=2^{\ell-3}$ and $m$ least with $T=b^m\ge2000kV$, $T<2000kbV$. Consequently $\log_2 T\le7k/20+11+2(\ell+1)\le2k/5$. The last inequality follows already at $\ell=12$, $k=4096$ and survives doubling the lower endpoint of the block. Thus $m\le k/20$. For all $a\le2b-1$, its odd part divides $\mathrm{lcm}(1,\ldots,k-1)$. For the power of two in $a b^j$ we need at most $m(\ell-3)\le2k/5$ while $v_2(G)\ge k-2\ell-1$ by the digit-sum formula. This covers all digit choices.

With the manuscript parameters $L=\lfloor39k/100\rfloor$, $s=\lceil k/16\rceil$, $J=\lceil k/4\rceil$, $g=1$, we have $L-\pi-s+1\ge0.1675k-1\ge0.16k$, $H-\pi-2s\ge0.215k-3\ge m$ and $k-\pi-2s-2m\ge0.615k-2\ge 2J$. All rounding losses are included.

The largest $H$ terms of $M$ are at least $2^{\ell-1}$, so $\log_2 M\ge11(k-1)/2\ge4k$. Also $h\ge(k-1)/2-1-k/16\ge\lfloor(k-1)/3\rfloor$. Setting $u=\lfloor(k-1)/3\rfloor$, $\binom K h\ge\binom K u\ge3^u\ge2^{k/2-2}$ by the disjoint triples argument, and $v_2(M)\ge k-\ell-2$. This proves $C\le4M2^{-k/2}$. Since $T,k\le\sqrt M$ and $k+4\le2^k$, $k+3T+\pi\lfloor\sqrt M\rfloor\le(k+4)\sqrt M\le M 2^{-k}$. Rounding $S_*$ up adds less than or equal to $31!<2^{113}\le M2^{-k/2}$. Hence $S_*\le(992\cdot 5+1)M2^{-k/2}\le M2^{-0.45k}$.

For each prime let $f_i=v_p(r+i)$, $F=\sum f_i$, $a=v_p(M)$. Then $F\ge a$ and $v_p(d_i)=\max(0,f_i-(F-a))$. If any summand is positive, summing subtracts $F-a$ at least once from at most $F$, and if none is positive the sum is zero. Thus the product of all defects divides $M$. Every exterior rank has at least $0.16k$ later-or-equal entries, giving $d_i^{0.16k}\le M\le k^k$, hence $D_i\ge M/k^7$. Because $7(\ell+1)\le0.1k$, $S_*U\le M/k^7$. This holds for every exterior cap.

The bound $4k/X\le2^{-3\ell-1}\le2^{-32}$ ensures the cap is at most $M2^{-2k}$ after $s$ exterior steps unless already finished. Therefore $AU\le M/2^k$ for nested steps as needed. Before stopping $A>(T-2)/(2k)\ge999V$ and $X\ge240k$. This handles the precision, size and reserve requirements even at the transition with $f=4k$. If all $J$ nested steps were needed, their final cap would be at most
$$M2^{-2k}(2/X)^J\le 2^{(\ell+1)k-2k+(1-4(\ell+1))k/4}=2^{-7k/4}.$$
This forces earlier termination, since each legal step has positive integral output. Nothing requires a site beyond the permitted budget.

## 7. Uniform ratio construction

For the three dyadic intervals starting at $2^{12}$, $2^{13}$ and $2^{14}$ the supplied $x$ lists pass direct multiplication of every inequality. The factorial test was performed by direct divisibility of the entire products, using $2^{\ell+1}$ instead of $2^{\lceil\log_2 k\rceil}$ for the extra power. The lower half-factorial and the allowance $2^{7k}$ are nondecreasing in each interval, and $X$ is constant.

For $\ell\ge15$ and $e=4(\ell+1)$, the use of two copies of a ratio in $[1+2^{-s-1},1+2^{-s}]$ supplies an increase of at least $2^{-s}$ in the running upper bound. Starting at $1+2^{-e}$ and processing decreasing $s$ gives the required starting allowance at every index and final value at least two. At $1\le s\le18$, $x=\lfloor 2^{s/2}\rfloor+1$ ensures $2^s\le x^2-1\le2^{s+1}$. The lower inequality follows by integrality, and the upper by $2\cdot 2^{s/2}\le2^s$ for $s\ge2$, separately $x=2$ at $s=1$.

I recomputed the coefficients of the two quartics in $z^2$ by elementary symmetric functions. Their difference in descending order is $(0,0,0,0,1210809600)$. Write $C_0=1210809600$, $y_s=(C_0 2^s)^{1/8}$, $\lambda=213/200$, $\beta=27/25$. We have $y_s>70$ for $s\ge19$. The checks $(\lambda^2-1)70^2\ge625$ and $(\beta-\lambda)70\ge1$ imply $q_s^2-625\ge y_s^2$ and $q_s\le\beta y_s$ for $q_s=\lceil\lambda y_s\rceil$. Then $v_s\ge C_0 2^s$, $u_s\le\beta^8 C_0 2^s<2C_0 2^s$, proving the required ratio. In particular $V\ge X$. The size inequality $U<2^{e(e+67)}$ follows by multiplying the two copies of $2^{s+33}$ per index. At $e=64$, $20e(e+67)<7\cdot 2^{15}$. The difference $2e(e+67)-(e+4)(e+71)=e^2+59e-284$ is positive thereafter, proving the size bound by induction.

For factorial divisibility, the checks at $s\le6$ and the two lists of distinct factors at $7\le s\le18$ give cost $4\cdot6\cdot10+4\cdot514$. At $s\ge19$ the sixteen integers $q_s\pm c$ with $c$ in either of the two disjoint sets of four offsets are positive and distinct. At the three lower endpoints, direct eighth powers give $y_{19}>70.8$, $y_{35}>280$ and $y_{44}>610$. For the spacings $d=6,2,1$ respectively the lower factors $0.68,0.18,0.09$ used in the manuscript are strictly below $2^{d/8}-1$. Even in the closest case $1.065\cdot0.68\cdot70.8-1=50.27336>50$. Thus the width-50 intervals are disjoint within each residue class of the row. The upper endpoints $y_{34}<260$, $y_{43}<568$, $y_{64}<3500$ are again checked by integer eighth powers.

Each group of distinct positive factors contributes at most its largest element to the factorial index. Combining by the multinomial divisibility gives total cost $8468+2(q_e+25)$ for $UV$. Two extra factorial positions per power of two suffice since $2^t\mid(2t)!$. At $\ell=15$ the total is bounded by $8468+2(1.065\cdot3500+26)+32=16007<16383$. Increasing $\ell$ by one multiplies $y_e$ by $\sqrt2$, and the resulting upper bound grows by less than two. Hence the allowance $2^{\ell-1}-1$ remains sufficient for all later blocks.

## Interpretation

The proof uses separate arithmetic for $50\le k<4096$ and universal estimates from $4096$ onward. The numerical constants of the latter argument are verified at their bases, with induction or monotonicity as described above. The large-index calculation never assumes that testing a finite collection of sums settles an infinite tail. A Lean proof of the entire theorem additionally requires formal proofs of the existence and placement of the schedule data. These tests alone are not such a proof.

## 8. Simpler integer construction for the Lean variant

The paper’s ceiling-of-a-root construction is valid under the inequalities in section 7 of this report. A variant keeps the entirety of the ratio and packing argument in the natural numbers. Keep the listed first eighteen choices. Use
$$
(q_{19},\ldots,q_{26})=(76,83,90,98,107,117,127,139),\qquad q_{s+8}=2q_s.
$$
Let $u(z),v(z)$ denote the two polynomial products in the order used for the difference $u(z)-v(z)=C_0$. For the eight bases the three tests
$$
25\le q_s,\qquad 2^s C_0\le v(q_s),\qquad q_s^8\le 2^{s+1} C_0
$$
are direct integer inequalities. They persist under doubling, since $(2z)^2-a^2\ge4(z^2-a^2)$ and multiplying the four factors gives a multiplier of $256$. The upper bound uses $u(z)\le z^8$. Consequently the ratio requirements and $u_s\le 2^{s+33}$ hold for all indices. Taking two copies of each pair gives $2^e\le V\le U\le2^{e(e+67)}$ exactly as needed.

With these centers the prefix $U_{44}V_{44}$ divides $2570!$ by direct integer reduction. Starting at $s=44$, we have $q_s+51\le q_{s+1}$ by eight base checks and doubling. For each new index, all sixteen distinct linear factors belong to the interval $(q_s+25,q_{s+1}+25]$. Hence
$$
U_e V_e\mid2570!\,((q_e+25)!)^2\qquad(e\ge44).
$$
Use $e=4(\ell+1)$ and $D_\ell=2570+2(q_e+25)+2(\ell+1)$. At $\ell=15$ one has $q_{64}=3744$, $D_{15}=10140$ and $2(D_{15}+1)\le2^{15}$. The estimate $q_{e+4}\le q_{e+8}=2q_e$ gives the same inequality by induction on $\ell$. Therefore the factorial budget $\lfloor(k-1)/2\rfloor$ suffices once $k\ge2^\ell$. This argument changes only the choice of witnesses. It leaves the estimates and the conclusions used in the descent untouched.
