# A variant with a single type of pair for k ≥ 4096

Prepared for Scott Patterson with OpenAI Codex on 29 December 2026. This is a new argument for one range of the existing construction. It does not alter the finite checks in REPORT.md. The status file records how much of it has been checked in Lean.

## Parameters

Assume $k\ge4096$, $n\ge k!$, and take $\ell$ so $2^\ell\le k<2^{\ell+1}$. Set $t=\ell+1$, $K=k-1$, $M=K!$, $X=2^{4t}$. Use the ratio witnesses from SunTower.certified, with $X\le V\le U$, $U^{20}\le 2^{7k}$, and $UV2^t\mid G$ for $G=\lfloor K/2\rfloor!$. By construction these witnesses cover all the required intervals whenever the remaining multiplier has only prime divisors at most $2^t$. Every available modulus $D_i$ is divisible by $i!(K-i)!$, hence by $G$. It divides $M$ so its prime divisors are less than $k$.

Use
$$
a=2\lfloor K/4\rfloor,\quad w=\lceil 7k/20\rceil,\quad b=2^{\ell-4},
\quad m=\left\lceil\frac{w+11+t}{\ell-4}\right\rceil,\quad T=b^m.
$$
Then $V\le U\le2^w$. The inequality $300\ell+400\le2^\ell$ follows by induction from $\ell=12$. With $e=(\ell-4)m$ this implies
$$
w+11+t\le e\le w+11+t+\ell-5\le0.36k,\qquad m\le0.045k,
\qquad w+42\ell+14\le a.
$$
In particular $T\ge2000kV$. Put $v=\lfloor K/4\rfloor$. We have $2b-1\le\lfloor v/2\rfloor$ and $e\le v+\lfloor v/2\rfloor$. Taking the even factors of $G$, then the even factors of $v!$, gives
$$
2^{v+\lfloor v/2\rfloor}\lfloor v/2\rfloor!\mid G.
$$
This single divisibility gives $ub^j\mid G$ for every $1\le u<2b$ and $0\le j\le m$. All $m$ reserved pairs can use the same radix.

## Choosing the slope

Let $h=\lfloor k/2\rfloor-1-2^t/32$ and $C=\max(h!(K-h)!,M/2^{v_2(M)})$. Since $v\le h\le\lfloor K/2\rfloor$, we have $\binom K h\ge\binom K v\ge4^v$. The last bound follows by induction from $(d+1)\binom{N+1}{d+1}=(N+1)\binom N d$ whenever $4(d+1)\le N+1$. The even factors of $M$ give $2^a\mid M$, so $2^a C\le M$.

In the other direction $2^{4k}\le M\le2^{\ell K}$. Indeed, the top $\lfloor k/2\rfloor$ factors are at least $2^{10}$ each. Pairing the product for $M$ with a second copy in reverse order gives $i(k-i)\le (k/2)^2\le2^{2\ell}$. Write $Z=\lfloor\sqrt M\rfloor$. Then $k,T\le Z$ and $(k+4)2^a\le2^{2k}\le Z$, so $(k+3T+kZ)2^a\le M$. Take $S_*$ to be $31\cdot256(C+k+3T+kZ)$ rounded up to the next strictly larger multiple of $31!$. The rounding cost times $2^a$ is at most $M$, hence
$$
S_*2^a\le(2\cdot31\cdot256+1)M\le2^{14}M,\qquad
S_*U\cdot2^{42\ell}\le M.
$$
Use the usual choice of $r$, $q\in[1,31]$, $S=S_*/q$, and fixed rows for protected sites. Their total is at most $C+kZ$. The hypothesis SunStart.Selection gives the exact rounding and protection conditions.

## Finding enough sites

Use the product-of-defects lemma credited to @yxchen-leo in SunDefects.lean. Put $d_i=M/D_i$. The divisibility $\prod_i d_i\mid M$ and the upper bound $M\le2^{\ell K}$ show that at most $k/42$ sites have $d_i>2^{42\ell}$. Every other site has $D_i\ge S_*U$.

First reserve $m$ adjacent pairs, splitting them between the two halves so their numbers differ by at most one. There are $F\le4k/25$ protected sites. While reserving pairs in either half, at most $F+m+1$ positions have been excluded in that half. Each exclusion disallows at most two starting positions. There are enough remaining starts since $2(F+m+1)+1<\lfloor k/2\rfloor$.

Now put $L=\lfloor49k/100\rfloor$ and $s=\lceil13k/50\rceil$. The two sets of $L$ sites at the ends are disjoint. Each lies entirely in its respective half. At either end the number of unexcluded sites meeting the defect bound is at least
$$
L-F-(m+1)-\lfloor k/42\rfloor\ge s.
$$
This includes all rounding losses. As a check, the coefficient of $k$ left after the unrounded terms is $49/100-4/25-9/200-1/42-13/50=1/840$, enough for the three possible units of rounding loss. Use these sites in any order until the stopping test holds.

## One region and the stopping test

Start from the baseline of the ordinary argument. The baseline mass $B_0$ is at most $C+kZ+k+3T\le S/256$ and its moment $B_1$ lies in $[0,kB_0]$. In particular $T\le S$. Set $R=S-B_0$, $B=n-rS-B_1-\lfloor T/2\rfloor$, and $A=S$. In this range the schedule works for any starting cap up to $S_*$, so dyadic rounding of the cap is unnecessary. Then $A/2\le R\le A$. Also
$$
|200B-100kR|\le100S+100T+100kB_0\le kR
$$
because $S\le2R$, $255B_0\le R$ and $k\ge4096$. So the initial region has center $k/2$ and radius $k/200$.

Stop as soon as $2kA+2\le T$. Otherwise $A\ge1000V$ by integrality. Choose one good site on each side, $p<q'$. Both gaps between the region and its bracketing sites are at least $k/200$. At every step keep the same center and radius and take $f=128$, $\rho=127A/X$. We have $\rho\ge2$. Each lower bound for the unrounded share numerator in SunSchedule.Legal is at least
$$
\frac{kA}{400}-\frac{127kA}{2X}\ge \frac{kA}{500}\ge(q'-p)V,
$$
using $X\ge127000$. The maximal distance to the center is at most $k/2\le128(k/200)$. With $AU\le S_*U\le D_i$ the divisibility witnesses apply. Therefore the next region has cap $A'=\lfloor128A/X\rfloor$, again with the same center and radius.

Put $H=2^{4\ell-3}=X/128$. Since $A\le S_*$,
$$
A2^{a-14}\le M\le2^{\ell K},\qquad a-14+(4\ell-3)s>\ell K.
$$
For the strict inequality use $4s\ge k$, $\ell(4s-k)\ge12(4s-k)$ and $45s\ge11.7k$. It follows that $A<H^s$. Every nonterminal step has $HA'\le A$, so at most $s$ pairs are needed. The terminal region belongs to $[0,k]$. This gives the schedule required for the mixed-radix correction. Unused sites stay fixed at one. The ordinary block theorem then supplies the target sum and the LCM divisibility.
