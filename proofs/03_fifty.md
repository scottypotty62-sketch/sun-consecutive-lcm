# Where the cutoff 50 comes from

## Statement

The new standalone theorem SunFifty.explicit has no input other than integers $k\ge 50$ and $n\ge 0$. Its left side asks for a positive integer $r$ and $k$ positive integers of sum $n$ whose least common multiple is $\prod_{i=0}^{k-1}(r+i)$. Its right side is the inequality
\[
       n\ge N(k)=k+\sum_{p\mid k!}(p^{v_p(k!)}-1),
\]
with the sum over prime divisors only. SunFifty.answered derives both of Sun's LCM conclusions for this range, including coverage from $2^k-2$. The proof uses different certificates from the frozen preprint. It gives a second route through the large lengths. It still uses the ideas of prior contributors listed in papers/precedents.md.

## Three arguments and the interfaces between them

1. For lengths 50 through 300 the proof uses one small schedule record per length. There are 251 records, each with five paths and four radices. The 1,255 paths have a total of 79,000 steps. Only seven cyclic divisor families are needed.
2. For 301 through 4,095, thirteen interval certificates replace the per-length input. Each bounds the expense of the prime maxima, the guarantee at outer sites and the number of free positions throughout a range. See largereview/MIDDLE.md.
3. For 4,096 and above, an integer approximation ladder replaces all those finite choices. One kind of pair is sufficient at every step. See largereview/LONG.md. The latter uses a smaller common factor, so its local notation for the common divisor differs from that in the article.

The three arguments meet without an endpoint gap. Each uses the minimum and initial interval, then constructs a block for every target at or above $k!$. The ordinary proof for large $k$ in the original article and the formal proof of this cutoff have related architecture. The new proof does not certify the precise output of the article's original search program.

## Anatomy of one record

Take $K=k-1$, $M=K!$, $\pi$ the number of primes less than $k$, $\ell=\lfloor\log_2 k\rfloor$, and $L=\lfloor39k/100\rfloor$. Define $G=\gcd(M,k!/\operatorname{lcm}(1,\ldots,\lfloor k/2\rfloor))$. Free positions have an available divisor divisible by $G$. A list of exterior capacities and a single lower bound at the interior positions specify the required sizes of those divisors. We use $s$ exterior pairs and allow up to $J$ interior pairs. Their spacing parameter is $g$.

The S field is the **base** slope. It is a multiple of $\operatorname{lcm}(1,\ldots,31)$ and is at most $M$. The actual slope is $S/q$ for an integer $1\le q\le31$ chosen from the target by the circular spacing argument. The checker verifies enough room for all occupied positions, four digit pairs, the exterior pairs and the chosen nested pairs. It also checks
\[
992\bigl(k+3T+\max(h!(K-h)!,M/2^w)+P u\bigr)\le S,
\quad h=\lfloor k/2\rfloor-1-\lfloor 2^{\ell+1}/32\rfloor .
\]
Here $T$ is the product of the radices, $2^w$ divides $M$, $(u+1)^2>M$ and $P\ge\pi$. These requirements bound the total cost of the fixed entries and leave room for the virtual digits. The number 992 is $31\cdot32$.

Each early radix $b$ requires every integer $a$ from 1 to $2b-1$, multiplied by the product of the preceding radices, to divide $G$. For the last radix $z$ only the integers from 1 through $z$ are needed. These checks imply the correction lemma once the error falls below the terminal cap. They are implemented with the LCM of the tested interval, including every endpoint.

At exterior rank $j$, SunRank.enough gives at least $j+1$ eligible positions at each end. See proofs/02_rank.md. The finite test can replace its $E$ by the product
\[
         \prod_{d=1}^{L-1}d/\gcd(d,k).
\]
Indeed taking the valuation at $p$ sums the positive parts of $v_p(d)-v_p(k)$, exactly the factorial exponent in the rank argument. The nest only needs the central factorial cap $\lfloor k/2\rfloor!\,(K-\lfloor k/2\rfloor)!$.

## What the paths check

The five starts $\lfloor S/d\rfloor$ for $d=1,2,4,8,16$ handle all possible denominators. At each step a hexadecimal digit chooses one of seven certified rows and its orientation. The divisor net lemma applies to every actual site modulus $D$ with $G\mid D\mid M$. If the current cap is $A$, a token $(X,U,V)$ must satisfy $AU$ at most the required site capacity. The exact scalar conditions are in largereview/TailScalar.lean. They include $2X\le(f-1)A$, $32V\le A$ on the exterior, $16V\le A$ on the interior, and bounds on spacing and shrinkage. In particular every nested step has $f=2$. The next cap is $\lfloor f A/X\rfloor$. The final test is $2kA+2\le T$. A path may stop as soon as that inequality holds.

The geometric proof chooses the actual sites and actual positive divisors after the target is given. The path records alone would not imply a result about all sums. SunTail.finish proves that implication. It is invoked by SunTail.check_ok only after every rank, radix, startup and path hypothesis has been supplied. The list of 251 records is split into thirteen source modules solely to control checking resources. These thirteen batches have no relation to the thirteen length intervals in the next argument.

## Verification map

| Step | Proof entry point |
|---|---|
| Cyclic nets in two orientations | smallreview/cycle/SunCycles.lean and SunCycle.Base.direct, SunCycle.Base.reflected |
| Cost and capacity | SunStart.ranked_selection, SunRank.enough, SunTail.tax_bound |
| A path or a family of paths | SunTail.path_ok, SunTail.routes_ok |
| Converting a sheet of numbers to an exact sum theorem | SunTail.check_ok and SunTail.batch_ok |
| Complete finite range | SunFinite.explicit |
| Upper ranges | SunMid.exact_mid and SunLong.exact_large |
| Combined statement | SunFifty.explicit and SunFifty.answered |

All numerical lists and scripts are treated as untrusted data. The Lean declarations use proof reduction in the kernel. The direct theorem covering $k\ge 50$ does not assume the correctness of an external verifier.
