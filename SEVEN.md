# Two prime-power ratios force a normalized exponent above seven

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ write $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at corresponding positions. Suppose that at distinct positions
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\qquad w=\nu_q(X_i)
$$
with $p,q$ prime and $a,b>0$. Support matching implies $v,w\ge1$. The bases are distinct, since a common base would require two even endpoints with both upper entries divisible by four.

**Proposed theorem.** With both bases variable,
$$
 \boxed{\Lambda=\max(a/v,b/w)>7.}
$$
In particular at one position the valuation of the changing prime in the upper entry exceeds eight times its lower valuation. The proof uses the third support for consecutive ratios. The third ratio need not be integral.

The [separate threshold proof](ORDER_LIMIT.md) gives effective finiteness for every fixed upper bound below 8. Its dimension argument is not required for the exclusion through 7.

## 1. Coordinates

Put $d=j-i$, $h=U-R$, $z=2X_j/d-1$, $P=zh$. Then $z,h$ are integers of the same sign, $|z|\ge2$, and
$$
 h X_i=d(R-1),\quad h X_j=d(U-1),\quad
 R=1+(z-1)h/2,\quad U=1+(z+1)h/2.
$$
Interchanging the positions negates both $z$ and $h$. Either ratio is less than three times the other. We have $P=R+U-2$, $P/4<R,U\le P$.

For completeness exclude $|h|=1$ as in [CROSS_ORDERS.md](CROSS_ORDERS.md). Order the positions so $h=1$. Then $q\mid d(R-1)$ and $q\mid R+1$, so $q\mid2d$ and $U=2^b=:T\ge4$. The two lower entries are $d(T-2),d(T-1)$ and their partners are $dT(T-2),d(T-1)^2$. If the third entry comes last, its values are $T$ and $T^2-2T+2$, the latter greater than 2 and congruent to 2 modulo 4. If it comes first, its values are $T-3$ and $T(T-2)-1$, coprime with the second greater than 1. If it lies between them, the values are $2T-3$ and $2T(T-2)+1$, with twice the latter congruent to $-1$ modulo the former. Each violates support matching. Thus $|h|\ge2$.

## 2. Two different local orders

Choose labels with $a/v\le L$ and $b/w\le M$, where $L\ge M\ge1$. In particular the labels can put a normalized exponent exceeding 6 first. Let $\epsilon=1$ if a base is 2 and zero otherwise.

For an integer polynomial $F(Z,H)$, set $J=\deg_H F$. Form the two polynomials
$$
 B_\sigma(A,S)=(1-A)^J F\left(\sigma(2A-1),\sigma\frac{1-S}{1-A}\right),
 \qquad \sigma=+1,-1.
$$
Require $r+Ls\ge n$ for each nonzero term $A^r S^s$ of $B_+$, and $r+Ms\ge m$ for each such term of $B_-$. We claim that if $F(z,h)\ne0$ then
$$
 |F(z,h)|\ge 2^{-\epsilon\max(n,m)} R^{n/L} U^{m/M}. \tag{1}
$$

At $p$ use $\sigma=+1$, $A=X_j/d$, $S=R$. For odd $p$, $1-A$ is a unit at $p$ and each term has valuation at least $rv+sa\ge an/L$. At 2 a loss of $n$ suffices. If $v=1$, the required valuation $an/L-n$ is nonpositive. Otherwise $1-A$ is a unit and $\nu_2(A)\ge v-1$. When $r\le n$ the loss is at most $r$. When $r>n$ use $r(v-1)\ge n(v-1)\ge an/L-n$. At $q$ take $\sigma=-1$, $A=-X_i/d$ and $S=U$, yielding the same evaluation $F(z,h)$ and the corresponding bound with $M,m,b,w$. This proves (1).

In the mixed case $(L,M)=(7,6)$ we allow both parities in one polynomial. This lets us demand different orders without paying the cost of the weaker valuation at both positions. When $L=M$ we can use a single parity and equal orders.

## 3. Five certificates

Assume $\Lambda\le7$ and put $D=\max(a,b)$. The table specifies the cases and links to the integer certificates.

| Bases | Degree range | $(L,M)$ | $B$ | Intervals |
| --- | --- | --- | ---: | ---: |
| Odd | $2\le D\le3$ | $(3,3)$ | [36](seven_36.json) | 2 |
| Odd | $4\le D\le5$ | $(5,5)$ | [60](seven_60.json) | 4 |
| Odd | $6\le D\le12$ | $(7,6)$ | [133](seven_133.json) | 21 |
| Odd | $D\ge13$ | $(7,7)$ | [273](seven_273.json) | 22 |
| One even | All | $(7,7)$ | [650](seven_650.json) | 18 |

For odd bases $D=1$ is impossible since the larger prime would divide $|d|$ times one less than the smaller prime. In the mixed row a normalized exponent above 6 must have valuation one and degree 7. If both exceed 6, the two ratios are seventh powers of distinct odd primes. Writing $p<q$ after reordering, $q^7-p^7\ge7p^6$, whereas $|h|\le 2(p^7-1)/q<2p^6$ by the placement identities. Thus the mixed bounds apply after labeling.

**Size test.** To prove $P<2^B$ in a row, assume the contrary. We have $|z|\ge X_j/2\ge R^{1/L}/2$. Also $h-1=U-1-R$ and $d(U-1)=hX_j$, so $h-1\ne0$ is divisible by $p^{\min(a,v)}$ with at most one power of 2 lost. To obtain a lower bound for $|h|$, orient the positions with $h>0$ just for this estimate. Both exponents are at most $L$ after normalization. Consequently
$$
 \min(|z|,|h|)\ge (P/4)^{1/L}/2.
$$
This gives $|z|\ge128$ and $1/10\le t=\log|z|/\log P\le9/10$ in every row. Thus $R,U\ge (127/256)P>2^{-51/50}P$.

For an interval certificate set $W=n/L+m/M$ and $e_{ij}(t)=it+j(1-t)-W$. For $F=\sum c_{ij} Z^iH^j$ we check at the two endpoints that all its term exponents $e_{ij}$ are negative and
$$
 \sum_{i,j}|c_{ij}|\,2^{B e_{ij}(t)+(51/50)W+\epsilon\max(n,m)}<1. \tag{2}
$$
The exponents are affine and the sum is convex, so the bounds hold throughout. By the triangle inequality and $P\ge2^B$, (2) forces $|F(z,h)|$ strictly below the right side of (1). Hence $F(z,h)=0$.

Each interval supplies two such polynomials. Their resultant in $H$ is nonzero and has no integer root with $|Z|\ge2$. This contradicts simultaneous vanishing at $(z,h)$. Checking negative roots is important when the order of the positions is prescribed. The intervals cover $[1/10,9/10]$ in each row.

**How to check the data.** The [exact verifier](check_seven.py) reads parameters $[L,M,B,\epsilon]$. Each row $[l,r,[n,m,i],[n',m',j]]$ covers $[l/100000,r/100000]$. Polynomial indices start at zero and the triples in each polynomial are $[i,j,c_{ij}]$. The verifier expands both cleared expressions, checks their orders and verifies the two endpoint inequalities with rational upper bounds on powers of two. It rounds exponents up to multiples of $1/64$ and bounds each fractional power by six integer square roots and a final exact power check.

For bidegrees $(I,J)$ and $(K,T)$ the resultant in $H$ has $Z$-degree at most $IT+KJ$ by the Sylvester determinant. The verifier evaluates univariate resultants at that many plus one consecutive integers, avoiding drops of either $H$-degree. Exact Newton interpolation recovers the resultant. After stripping factors at $0,1,-1$, either a modulus rules out all residue roots or the program checks integer roots directly. The [verification log](check_seven.log) covers 133 polynomial entries across 67 intervals.

**How the coefficients were found.** We reused the first two small-degree cases of [the preceding construction](CROSS_ORDERS.md). For the new rows we sorted monomials by $it+j(1-t)$ at trial points and imposed both sets of vanishing conditions by rational linear algebra. We computed an integer kernel basis, scaled columns by powers of two approximating the relative monomial sizes and used LLL to find short combinations. All search choices, including the floating-point estimates used to propose intervals, are dispensable once the integer certificates are checked.

## 4. Checking the finite ranges

Return to arbitrary labeling. Put the larger degree first for an odd pair and put base 2 first otherwise. Thus the second base $q$ is always odd. With $g=|U-R|\ge2$,
$$
 X_i=\frac{|d|(R-1)}g,\qquad X_j=\frac{|d|(U-1)}g,\qquad q\mid X_i,\quad p\mid X_j.
$$
Since $g\le2(R-1)/q$ and $R<3U$, the difference of powers gives
$$
 |q-R^{1/b}|\le g/R^{(b-1)/b}<2R^{1/b}/q<6.
$$
Thus the floor of the exact root plus or minus six includes every possible $q$.

The [GMP program](seven_search.cpp) sieves odd first primes below $2^{\lceil B/a_{\min}\rceil}$ and enumerates first degrees $a$ in the row with $R<2^B$. For base 2 it uses $1\le a<B$. Test $1\le b\le a$ for odd pairs and $1\le b<B$ otherwise, stopping once $3^b>3R$ is guaranteed. All odd integer bases in the root interval are permitted, including composites. Require $R/3<U<3R$, $U<2^B$, $g\ge2$ and
$$
 gp\mid 2(U-1),\qquad gq\mid 2(R-1).
$$
Doubling the lower entries preserves both divisibilities if the true distance is one.

The [Python audit](audit_seven.py) reuses [the root routines and enumeration](audit_cross.py) with these new ranges. It orders the odd search by degree, filters first by $q\mid R-1$ (necessary by oddness) and tests the two distances separately. Both implementations share the analytic reduction. Counts include repeated representations and reflect different filters.

| $B$ | First rows | [GMP tests](seven_search.log) | [Python tests](audit_seven.log) | Survivors in either |
| ---: | ---: | ---: | ---: | ---: |
| 36 | 23,562 | 286,345 | 19 | 0 |
| 60 | 4,074 | 103,678 | 61 | 0 |
| 133 | 387,760 | 14,922,939 | 1,017 | 0 |
| 273 | 273,406 | 24,515,004 | 22,384 | 0 |
| 650 | 649 | 203,094 | 100,457 | 0 |
| **Total** | **689,451** | **40,031,060** | **123,938** | **0** |

This excludes every remaining case with $\Lambda\le7$, including equality. No earlier numerical bound is needed.

## Reproduction and limits

Use Python 3 with python-flint (tested with 0.9.0), GNU C++17 and GMP. Keep assertions enabled. From the repository root run

~~~sh
python3 check_seven.py > /tmp/check_seven.log && diff -u check_seven.log /tmp/check_seven.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all seven_search.cpp -lgmpxx -lgmp -o /tmp/seven_search
/tmp/seven_search > /tmp/seven_search.log && diff -u seven_search.log /tmp/seven_search.log
python3 audit_seven.py > /tmp/audit_seven.log && diff -u audit_seven.log /tmp/audit_seven.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed the proposed arguments and ran the checks. All three logs were reproduced. The separate theoretical proof is a mathematical argument and is not certified by the programs. Independent review is pending. The general problem and the unrestricted two-power case remain open in this work.
