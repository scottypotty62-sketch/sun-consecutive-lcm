# An adaptive slope for lengths 23 through 32

This extends the finite construction of [EXTENSION.md](../intermediate/EXTENSION.md) to \(23\le k\le32\) for every \(n\ge k!\). Retain its notation \(K=k-1,\ H=\lfloor k/2\rfloor,\ M=K!\), coefficient capacities \(A_i=i!(K-i)!\), common divisor \(G_k\), and maximum-valuation assignment of primes \(p<k\). Let \(\pi\) denote the number of these primes. The slope selection in this section replaces the initial pigeonhole argument.

Run **python3 verify.py** in this folder. The only other required files are **plans.py**, **profiles.cpp** and **quad.cpp**, using Python 3.10 or later and g++ supporting C++17 and unsigned 128-bit integers. The optional **witnesses.py** builds explicit examples at every scale and checks the sum and LCM directly. No search files or external libraries are required.

## Inputs to the descent

For each length **plans.py** supplies an integer \(S_*\) and a short list of scales \(d\), including 1. Each row
\[
 d\longmapsto(\nu,s,g,D,100\eta)
\]
requests a block with coefficient mass \(S=dS_*\) and at most \(b=\pi-\nu\) assigned sites. Here \(s,g,\eta\) have their earlier meanings and \(D\) is the positive integer used in the target fraction \(1/(2+D)\) for the nested steps. Every row satisfies \(S\le M\).

Let \(Q=83/200\) and \(\lambda=61/100\), except that \(\lambda=43/100\) for \(k=26,d=77\). At length 25 use \(Q=43/100,\ \lambda=4/5\) instead. The desired initial conditions are \(\lambda S\le R\le S\) and \(QK R\le B\le(1-Q)K R\), where \(R=S-B_0,\ B=n-rS-B_1\) as before.

The four-site correction now uses \(L_0=128,\ U=1660\), with the table based on \(G_{23}\) and checked for gaps \(2\) through \(30\) and shifts of absolute value at most 6. The verifier checks \(G_{23}\mid G_k\) at each length. Set
\[
 E=\lfloor\sqrt M\rfloor
       +\pi\, 2^{\lceil\operatorname{bitlength}(M)/3\rceil}
       +k+2U.
\]
The fixed coefficients have product dividing \(M\). When arranged in decreasing order, the second is at most \(\sqrt M\), and every subsequent one is at most \(M^{1/3}\). Thus \(E\) covers all starting mass except the largest fixed coefficient, including the ordinary ones and the virtual aggregate for the exact correction.

Suppose the largest fixed coefficient occurs at site \(i\) and is at most \(c\). Suppose also \(|n/S-r-K/2|\le e\). The following test suffices for the desired initial conditions.
\[
 S-c-E\ge\lambda S,\qquad
 eS+|i-K/2|c+KE/2
 \le (1/2-Q)K(S-c-E).                                      \tag{1}
\]
Indeed \(B_0\le c+E\), and the left side of the second inequality bounds
\(\left|B-KR/2\right|\) by subtracting the midpoint contributions to the starting moment.

## Recording the possible valuations

Take \(S=S_*\) and \(r\) nearest \(n/S_*-K/2\), so that \(e=1/2\). Assign each prime to a site maximizing its valuation, breaking ties in favor of the site nearest the midpoint \(K/2\). Let \(i\) carry a largest fixed coefficient, and put \(y=r+i\).

For each prime \(p<k\) write \(P_p=p^a\) for its largest power at most \(k\). A block of length \(k\) contains a multiple of \(P_p\), so any site assigned \(p\) is divisible by \(P_p\). Record one of the following states for \(v_p(y)\). The cap \(m\) is usually 1. For lengths 23, 24 and 25 take \(m=2\) at \(2,3,5,7,11\), with the single further change to \(m=6\) at \(p=2\) for length 23.

* State 0 records the interval \([0,a-1]\).
* State \(u\) with \(1\le u<m\) records the exact valuation \(a+u-1\).
* State \(m\) records the interval \([a+m-1,\infty)\).

An initial assignment to site \(i\) requires a nonzero state. When the state records the exact value \(a\) and \(|2i-K|>P_p\), it can also be excluded. In fact the site one \(P_p\) closer to the midpoint is still inside the block, is strictly nearer the midpoint, and is divisible by \(P_p\). It has either larger valuation or an advantage in the tie rule.

Let \(I_i\) consist of the primes allowed by these tests, and put
\[
 C(j,I)=\prod_{p\in I}p^{v_p(A_j)} .
\]
Thus the largest fixed coefficient is at most \(C(i,I_i)\). If (1) holds with \(c=C(i,I_i)\), scale 1 suffices.

## Rescaling at a large coefficient

The verifier exhausts every index \(i\) and every state vector. For each combination failing the initial test it finds a listed scale \(d>1\) dividing the product of the prime powers determined by the lower endpoints of the recorded valuation intervals. Consequently \(d\mid y\). Take
\[
 S=d S_*,\qquad r'=y/d-j_0,
\]
where \(j_0\) is a suitable index. Writing \(n/S_*=r+K/2+\epsilon\) with \(|\epsilon|\le1/2\), we have
\[
 |n/S-r'-K/2|\le e_d
      :=\frac{|(2j_0-K)d+K-2i|+1}{2d}.
\]
The routine **refine_cases** tries \(j_0\) nearest \(K/2+(i-K/2)/d\) and its two neighbors, considering only indices in the block. It accepts a choice only on verifying (1), in particular \(e_d<(1/2-Q)K\). Since \(n/S\ge k\), this ensures \(r'>0\).

The new block contains \(y/d\) at \(j_0\). Assign primes afresh, now breaking ties against \(j_0\) when possible. Subtract \(v_p(d)\) from the recorded valuation endpoints to obtain the interval \([l,h]\) for \(v_p(y/d)\), with the upper bound possibly infinite.

* If \(l>a\), or \(l=a\) and \(P_p>\max(j_0,K-j_0)\), then \(j_0\) is the unique site divisible by \(p^l\). The prime is forced there.
* Otherwise permit the prime at \(j_0\) only if \(h>a\), or if \(h=a\) and \(P_p>\max(j_0,K-j_0)\). Indeed when \(h<a\) the required divisibility is impossible. When \(h=a\) and an offset of absolute value \(P_p\) is available, any central value divisible by \(P_p\) has another such multiple in the block, so the tie rule suffices.
* At \(j\ne j_0\) in the nonforced case require \(p^l\mid j-j_0\), since the new value must be divisible by \(P_p\) and \(l\le a\). If \(h<a\), also exclude offsets divisible by \(p^{h+1}\), as adding such an offset leaves the valuation below \(a\).

Write \(I_j\) for the permitted prime set at each new site. The verifier checks (1) for **every** \(j\) with \(c=C(j,I_j)\), \(S=dS_*\) and \(e=e_d\), since the largest fixed coefficient may have changed position. If \(f\) primes were forced at \(j_0\), at most \(\pi-\max(0,f-1)\) sites were assigned. The verifier requires \(\nu\le\max(0,f-1)\), which guarantees the site savings requested by the chosen row.

For example, in length 23, a set of large powers at the same site might make the original mass too small. The additional states for 2 allow a factor of 2, 4, 8, 16 or 32 to be removed from that site when this precludes its receiving the full 2-part again. Other prime powers can remain forced there. This explanation is illustrative. The exact coverage of all states, including the unbounded ones, is checked in the program.

## Descent and finish

Use the exterior and nested pairs and the affine rounding argument of [EXTENSION.md](../intermediate/EXTENSION.md). In the site counts, position bounds, and formula for the correction capacity replace the prime count \(\pi\) by the certified upper bound \(b\) on the number of assigned sites. These arguments count occupied sites only. The actual set of primes assigned and the product bound on the fixed coefficients still use all primes below \(k\).

At every free position the selected divisor set is now the divisors of \(\operatorname{lcm}(G_k,A_i)\). The routines **profiles.cpp** and **affine_bound** regenerate and check all binary-interval profiles and all affine error bounds. The residual starts at cap \(S=dS_*\) with the \(\lambda,Q\) stated above. The target for the four-site finish is
\[
 R\le \left\lfloor \frac{(1660-128-2)\,2(H-b-s-1)}K\right\rfloor.
\]
The verifier checks every listed plan through this target, and **quad.cpp** checks the exact four-site identity with the updated bounds. The same mass and moment calculation completes the proof.
