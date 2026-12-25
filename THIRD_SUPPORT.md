# Using the third position to cross eight in Erdős #850

25 December 2026 · Computer-assisted partial result proposed for review

Write $X_i=x+i$ and $Y_i=y+i$ for positive integers $x<y$ and $i=0,1,2$. Assume matching prime supports at corresponding positions. At two different positions suppose

$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\quad w=\nu_q(X_i),\quad \Lambda=\max(a/v,b/w).
$$

The exponents are positive and the bases prime. Matching gives $v,w\ge1$. The bases are distinct since a common base would force both upper endpoints to be multiples of four. At the remaining position $k$ put

$$
 A=X_k,\qquad G=\gcd(A,Y_k),\qquad D_k=A/G.
$$

Here $D_k$ is the reduced denominator of the third ratio. In particular $\operatorname{rad}(A)=\operatorname{rad}(Y_k)\mid G$.

**Proposed theorem.** Each row is a sufficient condition for the conclusion, with no bound on the bases or heights.

| Hypothesis | Equivalent condition | Conclusion |
| --- | --- | --- |
| $G\ge A^{7/10}$ | $D_k\le A^{3/10}$ | $\Lambda>8$ |
| $G\ge A^{5/6}$ | $D_k\le A^{1/6}$ | $\Lambda>9$ |
| $G\ge A^{19/20}$ | $D_k\le A^{1/20}$ | $\Lambda>10$ |

For example, the last row applies if the third ratio is integral. The first applies whenever $\operatorname{rad}(A)\ge A^{7/10}$. A putative match with $\Lambda\le8$ must have **both** $G<A^{7/10}$ and $A/\operatorname{rad}(A)> A^{3/10}$. The theorem leaves this possibility open. [A companion argument](THIRD_LIMIT.md) treats the asymptotic comparison separately.

## 1. Divisibility at a third point

Write $d=j-i$, $h=U-R$, $z=2X_j/d-1$, $P=zh=R+U-2$. The identities in [SEVEN.md, §1](SEVEN.md) give

$$
 h X_i=d(R-1),\quad h X_j=d(U-1),\quad
 hX_iX_j=d(y-x),\quad
 R=1+(z-1)h/2,\quad U=1+(z+1)h/2.
$$

In particular $z,h$ are integers of the same sign, $P/4<R,U\le P$, and $|h|\ge2$ by the consecutive-ratio argument there. For endpoints take $j=2,i=0$. Otherwise take $i=1$ and let $j$ be the selected endpoint. This makes

$$
 z_0=(i+j-2k)/d\in\{0,3\},\qquad z-z_0=2A/d.
$$

For endpoints set $K=G$, and for adjacent positions set $K=G/\gcd(G,2)$. Then

$$
 K\mid z-z_0,\qquad K\mid h,\qquad \gcd(K,pq)=1.
$$

Indeed $G\mid y-x$ and $G\mid A$. For endpoints $A$ is coprime to $X_i X_j$, and for adjacent positions their gcd divides 2. This proves both divisibilities. Any odd common prime with $pq$ would divide lower entries at different positions. If a selected base is 2 and $4\mid G$, its upper entry and $Y_k$ would both be divisible by 4, which is impossible. In the endpoint case even a common factor 2 with $G$ is impossible by adjacency to $k$.

## 2. A strict size test

Fix a row $(L,\sigma)$ from the table, so $G\ge A^\sigma$, and suppose $\Lambda\le L$. Take $(B,\epsilon)=(21L,0)$ for odd bases and $(1000,1)$ for one even base. Assume $P\ge 2^B$ and put $t=\log|z|/\log P$.

As in [SEVEN.md, §3](SEVEN.md), $\min(|z|,|h|)\ge (P/4)^{1/L}/2$. For the estimate on $h$ alone, orient with $h>0$ and use the nonzero integer $h-1=U-1-R$, divisible by $p^{\min(a,v)}$ up to one factor of 2. Thus $|z|,|h|\ge512$ and $R,U\ge(511/1024)P>2^{-51/50}P$. At the central position $A=z$, while at a remaining endpoint $A=|z-3|/2\ge(509/1024)|z|>2^{-51/50}|z|$. Consequently

$$
 P^{\sigma t}2^{-C}\le K\le |h|=P^{1-t},
 \quad C=\begin{cases}0&z_0=0,\\1+51\sigma/50&z_0=3.\end{cases}
$$

In particular $1/L-(1+2/L)/B\le t\le(1+C/B)/(1+\sigma)$, so $0.08\le t\le0.63$.

For an integer polynomial $F(Z,H)$ of $H$-degree $J$ require each nonzero term $T^r S^s$ of both polynomials

$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right)
$$

to satisfy $r+Ls\ge n$, taking the two signs together. Also require every term of $F(z_0+T,H)$ to have total degree at least $m$. If the integer value is nonzero then

$$
 |F(z,h)|\ge 2^{-\epsilon n}(RU)^{n/L}K^m. \tag{1}
$$

The first two prime bounds are [SEVEN.md, §2](SEVEN.md) with equal orders. The third follows by substituting $T=z-z_0,H=h$ and using coprimality from §1.

For every term $c_{ij} Z^iH^j$ set $\Delta_{ij}=it+j(1-t)-2n/L-\sigma tm$. Check at both ends of a closed interval that all $\Delta_{ij}<0$ and

$$
 \sum_{i,j}|c_{ij}|\,2^{B\Delta_{ij}+(51/50)(2n/L)+\epsilon n+Cm}<1. \tag{2}
$$

Linearity and convexity extend both tests throughout the interval. The left side bounds the ratio of the triangle-inequality estimate to the lower bound (1). Thus $F(z,h)=0$. Each interval supplies two such polynomials whose resultant in $H$ is nonzero and has no integer root with $|Z|\ge5$. Since $|z|\ge512$, this excludes simultaneous vanishing and proves $P<2^B$.

## 3. Exact certificates

| $L$ | Centre 0 | Centre 3 | Intervals, odd plus even | Polynomial entries |
| ---: | --- | --- | ---: | ---: |
| 8 | [data](third_8_0.json) | [data](third_8_3.json) | 18 + 11 | 48 |
| 9 | [data](third_9_0.json) | [data](third_9_3.json) | 18 + 12 | 52 |
| 10 | [data](third_10_0.json) | [data](third_10_3.json) | 20 + 12 | 57 |

The [checker](check_third.py) verifies coverage independently for each placement and parity. Parameters are $[L,u,v,z_0]$ with $\sigma=u/v$. Each case is $[B,\epsilon,\mathrm{rows}]$. A row $[l,r,[n,m,i],[n',m',j]]$ covers $[l/100000,r/100000]$. Polynomial indices start at zero and terms are $[i,j,c_{ij}]$.

The [shared exact routines](check_seven.py) expand the two cleared polynomials, bound powers of two by rounding exponents upwards to multiples of $1/64$ and using integer roots, and interpolate resultants at degree-preserving integers as explained in [SEVEN.md](SEVEN.md). The new checker also expands at $(z_0,0)$, checks (2) and strips resultant roots from $-4$ through $4$. It excludes further integer roots by modular tests or exact integer root finding. See the [complete log](check_third.log). The search used linear vanishing conditions and lattice reduction on scaled coefficients. The verifier only needs the stored integers.

## 4. Finite ranges and dependencies

The [previous proposed theorem](SEVEN.md) excludes $\Lambda\le7$. Thus $D=\max(a,b)\ge8$. For odd bases apply §2 with the row indexed by $\min(D,L)$, since $\Lambda\le D$ and the threshold on $G$ increases with the row index. Its bound is at most that shown below. For an even base use the target row itself.

| Bases | $D$ | $B$ | First rows | GMP tests | Python tests | Survivors |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Odd | 8 | 168 | 155,610 | 7,780,743 | 147 | 0 |
| Odd | 9 | 189 | 155,610 | 8,869,992 | 84 | 0 |
| Odd | at least 10 | 210 | 234,930 | 15,880,605 | 13,397 | 0 |
| One even | all | 1000 | 999 | 447,879 | 235,396 | 0 |

For this search alone reorder with larger exponent first in an odd pair, and base 2 first otherwise. Both ratios are below $2^B$ and $q$ is odd. From $|h|\le2(R-1)/q$ and $R<3U$ we have $|q-R^{1/b}|<6$ by the difference of powers. Thus the enumeration of [SEVEN.md, §4](SEVEN.md) applies unchanged. The [GMP driver](third_search.cpp) uses [seven_search.cpp](seven_search.cpp) to check $|h|p\mid2(U-1)$ and $|h|q\mid2(R-1)$. The [Python driver](audit_third.py) uses [audit_cross.py](audit_cross.py) to filter by $q\mid R-1$ and test each distance separately. The two computations share the mathematical reduction. [GMP log](third_search.log) · [Python log](audit_third.log).

## Reproduction

Use Python 3 with python-flint 0.9.0, assertions enabled, and GNU C++17 with GMP. To check the earlier bound as well, run the commands in [SEVEN.md](SEVEN.md).

~~~sh
python3 check_third.py > /tmp/check_third.log && diff -u check_third.log /tmp/check_third.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all third_search.cpp -lgmpxx -lgmp -o /tmp/third_search
/tmp/third_search > /tmp/third_search.log && diff -u third_search.log /tmp/third_search.log
python3 audit_third.py > /tmp/audit_third.log && diff -u audit_third.log /tmp/audit_third.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed the proposed argument, generated the certificates and reproduced all three logs. Independent mathematical review is pending. The general problem and the unrestricted bound above eight remain open in this work.
