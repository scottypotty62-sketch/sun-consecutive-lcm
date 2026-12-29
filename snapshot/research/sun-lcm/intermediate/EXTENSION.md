# A direct finite proof for 33 through 49

## Statement and use

For every integer \(33\le k\le49\) and every integer \(n\ge k!\), there exist \(k\) positive integers summing to \(n\) whose LCM is the product of \(k\) consecutive positive integers. This is the large-sum portion of [Sun's question](https://mathoverflow.net/questions/507228). The separate minimum and factorial-band results are needed to conclude the exact description of \(S(k)\).

We use the maximum-valuation assignment and mass and first moment strategy of the earlier Left to Solve proposals, in particular @yxchen-leo's notes 2736937 and 2736946 on the corresponding R1.H1 and the prior work cited in the main text. Here the finite descent uses exact divisor gaps on binary intervals, an affine error bound with an adjustable barycenter, and a terminal four-site construction. The choices in this section stand on their own for these lengths.

Run **python3 verify.py** in this folder, with Python 3.10 or later and g++ supporting C++17 and unsigned 128-bit integers. All arithmetic used to certify the result is integer or rational arithmetic. The script compiles two short enumeration programs in a temporary directory. No internet, search data or Python add-ons are needed. An optional **python3 witnesses.py** independently constructs examples after regenerating the gap profiles.

## Block and compulsory prime factors

Write \(K=k-1,\ H=\lfloor k/2\rfloor,\ M=K!\), and let \(\pi\) count primes **strictly below** \(k\). For a block \(x_i=r+i\) with \(0\le i\le K\), put
\[
 W=\prod_i x_i,\quad D_i=\gcd(M,W/x_i),\qquad A_i=i!(K-i)!.
\]
The two flanks of \(x_i\) show \(A_i\mid D_i\). We seek coefficients \(c_i\mid D_i\) to form the terms \(c_i x_i\).

Assign each prime \(p<k\) to a site maximizing \(v_p(x_i)\), with arbitrary tie-breaking. The fixed coefficient of an assigned site is the product of the full \(p\)-parts of \(A_i\) over its assigned primes. At a maximizing site, \(v_p(x_j)\le v_p(j-i)\) for \(j\ne i\), so the divisibility just proved gives \(v_p(W/x_i)=v_p(A_i)\). Thus \(c_i x_i\) attains the full \(p\)-part of \(W\). Primes at least \(k\) occur at at most one site. All coefficients divide their respective \(D_i\), hence the LCM is \(W\) regardless of how the unassigned sites are filled. Call those sites free.

For \(L=\operatorname{lcm}(1,\ldots,H)\), put
\[
 G_k=M\frac{\gcd(k,L)}L.
\]
Every free \(D_i\) is divisible by \(G_k\). Indeed for each \(p\)-power \(q<k\), at least \(\lfloor k/q\rfloor-1\) multiples of \(q\) remain on deleting \(x_i\). For \(k/2<q<k\) there is at least one remaining multiple, since any unique multiple is assigned. The combined lower bound is
\(\sum_{q=p^a<k}(\lfloor k/q\rfloor-1+[2q>k])\).
Compared with \(v_p(M)\) this omits one exactly for each \(q\le H\) not dividing \(k\). This proves the assertion.

## Slope, shift and mass bounds

Use the parameters \(s,g,w,\beta,d,\eta\) from **verify.py**, with the last two columns in the stored table rescaled exactly as in that program. Specifically the stored row is \((s,g,w,1000\beta,d,100\eta)\). Define \(B_*\) to be the smallest power of two exceeding \(k/2+B_*/(w+1)\), and
\[
 t=\tfrac12+B_*/(w+1),\qquad h=\lceil K/2-t\rceil,\qquad
 C_2=A_h,\qquad C_o=M/2^{v_2(M)} .
\]
The two adjacent reserve pairs introduced below have joint mass at most \(2U\), where \(U=2658\). Put
\[
 E_*=\pi\lfloor\sqrt M\rfloor+k+2U,\quad
 C=\max(C_2,C_o)+E_*,\quad
 Z=\max(t C_2,K C_o/2)+ K E_*/2 .
\]
Take \(S_*\) to be the least multiple of \(\operatorname{lcm}(1,\ldots,w)\) at least
\[
 \frac{w(Z+\beta K C)}{\beta K-1/2}.
\]
The verifier checks \(S_*\le M\) and all denominators below.

Two of the \(w+1\) points \(j n/(S_*B_*)\) modulo one, \(0\le j\le w\), have circular distance at most \(1/(w+1)\). Their index difference in absolute value is some \(u\in[1,w]\). With \(S=S_*/u\), the number \(n/S\) lies within \(B_*/(w+1)\) of a multiple of \(B_*\). Take \(r\) nearest to \(n/S-K/2\), positive since \(n\ge k!\) and \(S\le M\). The multiple is at a site within \(t\) of the midpoint \(K/2\), and no other such multiple occurs since \(B_*>K/2+t\). This site is the unique maximizer for 2, with fixed coefficient at most \(C_2\). The other fixed coefficients are odd and at most \(C_o\). The fixed coefficients have product dividing \(M\), so at most one exceeds \(\sqrt M\).

Apart from the two reserve pairs, all free coefficients start at one. The reserve pairs are initially represented by a virtual aggregate mass and moment, specified below, whose mass is positive and at most \(2U\) and whose moment lies between zero and \(K\) times this mass. The total starting mass \(B_0\) and moment \(B_1\) therefore satisfy
\[
 B_0\le C,\qquad |B_1-KB_0/2|\le Z .
\]
The residuals \(R=S-B_0,\ B=n-rS-B_1\) are integers satisfying
\[
 \lambda A\le R\le A,\qquad QK\le B/R\le (1-Q)K
\]
for \(A=S,\ \lambda=(A-C)/A,\ Q=1/2-(A/2+Z)/(K(A-C))\). In particular \(QK>\pi\) in every certified case.

## Which free sites to use

At the first \(s\) steps take the outermost free pair, then the next outermost, and so on. At step \(j=0,\ldots,s-1\) write the two positions as \(p,q\). Their deficits \(p,K-q\) are both in \([j,j+\pi]\) and sum to at most \(2j+\pi\).

After deleting the exterior prefixes and suffixes up to the last chosen pair, suppose \(v\) assigned sites were deleted as well. The middle interval has length \(k-2s-v\) and at most \(\pi-v\) assigned sites. Pair consecutive sites there starting at its left end. At least \(H-s-\pi\ge2\) disjoint pairs consist of two free sites. Reserve the first and last such pairs, at \(p_0,p_0+1\) and \(q_0,q_0+1\), for the exact finish. Their starting points are separated by
\[
 D=q_0-p_0\ \ge\ D_*:=2(H-s-\pi-1).
\]
Of the remaining free sites take the first \(J\) and last \(J\), with
\[
 J=\left\lfloor\frac{k-\pi-2s-4-g+1}{2}\right\rfloor\ge1.
\]
Pair them in nested order, starting from the inside. The pair at nested rank \(l\) starting with zero has width at least \(g+2l\). All these sites are between \(s\) and \(K-s\).

## An affine bound on downward rounding

At a free site use the divisors of \(D=G_k\), except for \(k=33,34,37\) where we use \(D=\operatorname{lcm}(G_k,A_i)\). All are legitimate choices by the block argument. The verifier determines numbers \(X_j\ge1\) for which every real
\[
 2^j\le z<2^{j+1},\qquad z\le D
\]
can be rounded to a divisor of \(D\) from below with error at most \(z/(X_j+1)\). This follows if consecutive divisors \(a<b\) bracketing any such \(z\) satisfy \(X_j(b-a)\le a\).

Here is how **profiles.cpp** checks the latter inequality. Write \(D=2^e F\) with \(F\) odd. Each odd divisor \(a\) of \(F\) has exponent \(l=\lfloor\log_2 a\rfloor\). The normalized integer \(2^{125-l}a\) is exact for all rows used. Sort the odd divisors by this integer. Each belongs to the sorted list of significands at every exponent \(l,\ldots,l+e\). Scan in this order and record the minimum integer quotient \(\lfloor a/(b-a)\rfloor\) of consecutive normalized integers, capping large values from above at \(2^{50}\). At the boundary between two exponents use the last entry of the first list and twice the first of the next, charging the gap to both lists. This checks all gaps. For the two largest lengths, divide out a power of 3 first to keep the odd part within 125 bits. A divisor rounding for \(z/r_0\) in the smaller integer produces one for \(z\) on multiplying by the removed factor \(r_0\). The routine **fill** takes the better of the direct and rescaled guarantees wherever applicable. If \(r_0\) has \(b\) binary digits, then \(z/r_0\) has exponent \(j-b\) or \(j-b+1\), and the code takes the weaker of those available bounds.

The step uses a simultaneous majorant \(a z+b\), where \(a,b\ge0\), for each of the two rounding errors on their respective domains. This is verified by checking
\[
 (1/(X_j+1)-a)\,z_{\rm hi}\le b
\]
at the upper end of the relevant part of every binary interval, which suffices also when the coefficient is negative. For nested steps one may take the weakest guarantee over all sites. The routine **affine_bound** checks every interval from scratch at its final iteration. How it finds a candidate has no bearing on validity.

## One descent step

Suppose the current integer residuals have \(R\in[\lambda A,A]\) and \(B/R\) between the current sites \(p<q\). The tighter interval assumed at all except the first step is \([p+Q(q-p),q-Q(q-p)]\). Let the next pair be \(p',q'\) and let the desired next interval be
\[
 [L_1,U_1]=[p'+Q'(q'-p'),q'-Q'(q'-p')].
\]
Choose \(\delta>0\) so that the distance of either current site to this interval is at most \(\delta(U_1-L_1)\). The choices below suffice.

* For exterior step \(j<s-1\) take \(Q'=\eta,\ \delta=(\eta+(1+\pi)/(K-\pi-2(j+1)))/(1-2\eta)\). Each endpoint moves inward by at most \(1+\pi\).
* At step \(s-1\) take \(Q'=1/(2+d),\ \delta=((K-2(s-1))/g-1+Q')/(1-2Q')\). The next pair is contained in the current interval and has width at least \(g\).
* From one nested pair to the next use \(Q'=1/(2+d),\ \delta=1/d=Q'/(1-2Q')\), since the next pair contains the current one.
* On the very last available step take \(\delta=0\), with no next interval required.

Take \(E>0,\ \rho=\delta E\). For any center \(c\in[L_1,U_1]\), solve the two linear equations
\[
 u+v=R-\rho,\qquad pu+qv=B-c\rho.
\]
Thus \(u=(qR-B-(q-c)\rho)/(q-p)\), and similarly for \(v\). The targets are \(1+u,1+v\). In the last step use \(\rho=0\). The verifier checks the following inclusive domains for both targets and checks that they lie between one and the corresponding \(D\).

1. At the first step, for a site of deficit \(i\) from its nearer end, put \(f(i)=(QK-i)/(K-i)\). Its target lies between \(1+\lambda A f(\pi-i)-\rho\) and \(1+A(1-f(i))\). Indeed the opposite deficit is at most \(\pi-i\). In the absence of the \(\rho\)-term, the share of \(R\) at the indicated site is at least \(f(\pi-i)\), and the opposite share is at least \(f(i)\). Here the center is between the two sites.
2. At subsequent exterior steps the bounds are \(1+\lambda A Q-\rho\) and \(1+A(1-Q)\), again with the center inside the pair.
3. At nested rank \(l\) the bounds are \(1+\lambda A Q-\rho(K-2s)/(g+2l)\) and \(1+A\). The lower bound follows from the formula for \(u\) and the span containing the next pair. Nonnegativity of both increments then gives the upper bound.

Write \(z_p=1+u,\ z_q=1+v\) and \(t_i=a z_i+b\). The parameters are certified to satisfy
\[
 \rho\le\lambda A,\qquad t_p+t_q\le a(A+2-\rho)+2b\le E.
\]
The decisive point is that one can arrange the direction of the remaining moment while retaining this bound. For \(x_+=\max(x,0)\) define
\[
 F_L(c)=\sum_{i=p,q}(L_1-i)_+t_i,\qquad F_U(c)=\sum_{i=p,q}(i-U_1)_+t_i.
\]
Their sum is at most \(\delta(U_1-L_1)E=\rho(U_1-L_1)\). Hence the affine function \(\rho(c-L_1)-F_L(c)\) is nonpositive at \(L_1\) and nonnegative at \(U_1\). Choose a zero. Then \(\rho(U_1-c)\ge F_U(c)\) as well.

Replace the initial ones by the divisors rounded down from the targets. With errors \(0\le e_i\le t_i\), the residuals become
\[
 R'=\rho+e_p+e_q,\qquad B'=c\rho+p e_p+q e_q.
\]
The two inequalities just obtained give \(L_1 R'\le B'\le U_1 R'\). On the last step \(0\le B'\le K R'\) follows immediately. Since \(R'\) is integral, \(A'=\lfloor(1+\delta)E\rfloor\) is a valid upper cap, with \(R'\ge \delta A'/(1+\delta)\). Set \(\lambda'=\delta/(1+\delta)\). Stop as soon as \(A'\le N\) for \(N\) below. The verifier checks this happens in at most \(s+J\) steps for every \(k\) and every possible \(u\).

## Four-site finish

Set \(L_0=256,\ U=2658,\ N=\lfloor (U-L_0-2)D_*/K\rfloor\). We now specify the virtual initial mass and moment at the reserve sites. With \(p=p_0,\ q=q_0,\ D=q-p\), take
\[
 b_0=L_0+1+\left\lceil(p+1/2)N/D\right\rceil,\qquad
 a_0=L_0+1+\left\lceil(K-q-1/2)N/D\right\rceil.
\]
Use mass \(T_0=a_0+b_0\) and moment \(pT_0+D b_0+\lfloor T_0/2\rfloor\). Both baseline totals \(a_0,b_0\) lie in \([L_0,U]\) and the moment lies in \([0,KT_0]\).

The residuals obey \(0\le R\le N,\ 0\le B\le KR\). Write \(T=T_0+R\) and \(Y=D b_0+\lfloor T_0/2\rfloor+B-pR\). Choose \(b\) nearest \((Y-\lfloor T/2\rfloor)/D\), put \(a=T-b\), and write
\(h=Y-D b-\lfloor T/2\rfloor\). Then \(|h|\le\lfloor D/2\rfloor\). Moreover \(b\) differs from \(b_0+(B-(p+1/2)R)/D\) by at most \(1/2+1/(2D)<1\), and \(a\) differs by the same amount from \(a_0+((q+1/2)R-B)/D\). Each of these two reference values lies in \([L_0+1,U]\) by the definition of \(N\). Integrality gives \(L_0\le a,b\le U\).

Let \(F=G_{32}\), checked to divide every relevant \(G_k\). Define
\[
 V_t=\{x-\lfloor t/2\rfloor:\ x,t-x\text{ positive divisors of }F\}.
\]
The following finite assertion is verified by **quad.cpp**. For all \(256\le a,b\le2658,\ 2\le D\le47,\ |h|\le\lfloor D/2\rfloor\), there is an integer \(j\) with \(|j|\le4\) such that, putting \(A=a+j,\ C=b-j\),
\[
 h+jD-[A\ {\rm even},\ C\ {\rm odd}]\in V_A-V_C.
\]
Here the bracket is one when both conditions hold and zero otherwise. Indeed the code determines divisibility by comparing prime valuations with the displayed prime-power formula for \(G_{32}\). Each set is stored as bits indexed by signed offsets. A nonempty intersection of one set with the shifted other set proves membership in their difference. If \(j=0\) works, the result is independent of \(D\). The code therefore loops over all applicable \(D\) only when that check fails.

Equivalently there are four positive divisors \(A-x,x,C-y,y\) of \(F\) with \(x+y=\lfloor T/2\rfloor+h+jD\). This follows by using \(C-y\) as the variable in \(V_C\) and expanding the two floors. In order at \(p,p+1,q,q+1\), their mass is \(T\) and their moment is \(pT+D C+x+y=pT+Y\), exactly the required values. Thus all coefficients are now legitimate, \(\sum c_i=S\) and \(\sum i c_i=n-rS\). The resulting positive terms sum to \(n\) and have LCM \(W\).
