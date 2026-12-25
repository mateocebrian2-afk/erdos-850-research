# Opposite multiplicity changes forced at the third position

25 December 2026 · Erdős #850 · Computer-assisted partial result proposed for review

For positive starts $x<y$ put $X_i=x+i$ and $Y_i=y+i$ for $i=0,1,2$. Assume matching prime supports at corresponding positions. At two different positions suppose

$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\quad w=\nu_q(X_i),\quad \Lambda=\max(a/v,b/w).
$$

Here the exponents are positive, $p,q$ are distinct primes, and $v,w\ge1$. Let $A=X_k$, $B=Y_k$ at the remaining position.

**Proposed theorem.** Every match with $\Lambda\le8$ satisfies both inequalities

$$
 \boxed{\gcd(A,B^3)<A^{99/100},\qquad \gcd(B,A^{16})<B^{19/20}.} \tag{1}
$$

In particular there must be **distinct** primes $\ell,s$ in the common support of $A,B$ with

$$
 \nu_\ell(A)>3\nu_\ell(B),\qquad \nu_s(B)>16\nu_s(A).
$$

Thus $\ell^4\mid A$ and $s^{17}\mid B$. In contraposition, **$\Lambda>8$** if $A$ is fourth-power-free, or $B$ is seventeenth-power-free, or either divisibility $A\mid B^3$, $B\mid A^{16}$ holds. The quantitative form follows by factoring $A/\gcd(A,B^3)$ and $B/\gcd(B,A^{16})$ into prime powers with exponents equal to the positive excesses. The two sets of primes are disjoint.

This strengthens the restrictions from [THIRD_SUPPORT.md](THIRD_SUPPORT.md) in cases with highly unequal multiplicities. The earlier ordinary gcd test remains useful for other multiplicity patterns. [A separate argument](MULTIPLICITY_POLYGON.md) retains all the third-position multiplicities asymptotically. The unrestricted bound above eight remains open.

## 1. Coordinates and finite ranges

Use $d=j-i$, $z=2X_j/d-1$, $h=U-R$, $P=zh=R+U-2$ and $z_0=(i+j-2k)/d$. In particular

$$
 z-z_0=2A/d,\quad hX_iX_j=d(B-A),\quad
 R=1+(z-1)h/2,\quad U=1+(z+1)h/2 .
$$

Normally take $j=2,i=0$ for endpoints, so $z_0=0$. Otherwise take $i=1$ and $j$ the selected endpoint, so $z_0=3$. Swapping the labels negates $z,h,z_0$.

Assume $\Lambda\le8$. By the proposed exclusion in [SEVEN.md](SEVEN.md) we may assume $\Lambda>7$, hence $D=\max(a,b)\ge8$. The consecutive-ratio exclusion in §1 there gives $|h|\ge2$. The finite searches in [THIRD_SUPPORT.md, §4](THIRD_SUPPORT.md) use only necessary tests on the **two** ratios. In particular their zero-survivor logs apply independently of any hypothesis on the third gcd. They exclude $P<2^{168}$ for odd bases with $D=8$, $P<2^{189}$ for $D=9$, $P<2^{210}$ for $D\ge10$, and $P<2^{1000}$ with one even base at every degree. We can therefore assume $P\ge2^{b_0}$ for each applicable bit cutoff $b_0$ below.

Set $t=\log_P|z|$. The size estimate in [SEVEN.md, §3](SEVEN.md) gives $\min(|z|,|h|)\ge(P/4)^{1/8}/2\ge512$, hence $0.1\le t\le0.9$. Also $R,U\ge(511/1024)P>2^{-51/50}P$. We use

$$
 A=|z|\quad(z_0=0),\qquad A\ge 2^{-51/50}|z|\quad(|z_0|=3),\qquad
 B\ge 2^{-21/10}P|z|.
$$

Indeed $A\ge(509/1024)|z|$ in the adjacent case, $X_i\ge(511/1024)|z|$ always, and $B\ge UX_i-2$. These constants follow from $(509/1024)^{50}>2^{-51}$.

For $F\in\mathbb Z[Z,H]$ of $H$-degree $J$, impose order at least $n$ in each of

$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right),
$$

taking simultaneous signs. Weights on $T^i S^j$ are $i+8j$ for plus and $i+Mj$ for minus, where $b/w\le M$. From [SEVEN.md, §2](SEVEN.md) the prime contributions of $p,q$ to a nonzero $F(z,h)$ have product at least $2^{-\epsilon n}R^{n/8}U^{n/M}$, with $\epsilon=1$ when a base is 2 and zero otherwise.

## 2. Lower entry with large multiplicities

Suppose $L=\gcd(A,B^3)\ge A^{99/100}$. For $F(z_0+T,H)$ require all terms $T^iH^j$ to have **$3i+j\ge r$**. At an odd prime dividing $L$ to exponent $e$, the factors $X_iX_j$ are units. Both $A,B$ are divisible by at least the prime power of exponent $\lceil e/3\rceil$. Hence $h$ has valuation at least $e/3$ and $z-z_0$ has valuation at least $e$. This contributes at least the prime power of exponent $er/3$ to a nonzero value. No such prime is a selected base.

For endpoints the same reasoning works at 2 if $2\mid L$, because the other positions are odd. For adjacency put $e=\nu_2(L)$. If $e\le1$ discard this factor, losing at most $r/3$ in the exponent. If $e\ge2$, then $4\mid A$ and $\nu_2(X_iX_j)=1$. Neither selected base can be 2, since its lower valuation would have to be at least $(b_0-2)/8>1$. We have $\nu_2(h)\ge e/3-1$. For $j\le r$ the term loses at most $r$ in valuation, and for $j>r$ use $j\max(0,e/3-1)\ge er/3-r$.

The total additional factor is at least $L^{r/3}2^{-r\,\mathbf1_{z_0\ne0}}$. The same valuation estimates give $|h|\ge L^{1/3}2^{-\mathbf1_{z_0\ne0}}$. Thus with $C=0$ at the centre and $C=1+51/150$ otherwise,

$$
 |h|\ge 2^{-C}P^{33t/100},\qquad t\le(1+C/b_0)100/133<0.78.
$$

Put $W=n/8+n/M$. For a nonzero evaluation the combined lower bound is $2^{-K}P^V$ where

$$
 V=W+33rt/100,\qquad K=(51/50)W+\epsilon n+Cr.
$$

The following cases give pairs of polynomials covering $[0.08,0.78]$.

| Bases and positions | $D$ | $M$ | $z_0$ | Bit cutoff and data |
| --- | --- | ---: | ---: | --- |
| Odd, endpoints | all | 8 | 0 | [168](weighted_168_0.json) |
| Odd, adjacent | 8 or 9 | 7 | 3 or $-3$ | [168 plus](weighted_168_3.json), [168 minus](weighted_168_-3.json) |
| Odd, adjacent | at least 10 | 8 | 3 | [210](weighted_210_3.json) |
| One even, endpoints | all | 8 | 0 | [1000](weighted_1000_0.json) |
| One even, adjacent | all | 8 | 3 | [1000](weighted_1000_3.json) |

For the mixed row put the normalized exponent above 7 first. It must equal 8 with lower valuation one, since $D\le9$. Both cannot exceed 7. Otherwise the ratios are eighth powers of distinct primes $m<n$ and the gap is at least $8m^7$ but at most $2(m^8-1)/n$ from the lower position belonging to the larger ratio. Thus $M=7$ and either sign of $z_0$ is possible.

## 3. Upper entry with large multiplicities

Suppose $U_{16}=\gcd(B,A^{16})\ge B^{19/20}$. Take the normal orientation and $M=8$. We now expand in the **upper** entry. Use the following chart variables and substitutions.

| Remaining position | $T$ | $S$ | $Z$ | $W_0(T)$ | $c$ |
| --- | --- | --- | --- | --- | ---: |
| Centre | $A$ | $2B$ | $T$ | $T^2-1$ | 2 |
| Endpoint | $dA$ | $dB$ | $2T+3$ | $(T+1)(T+2)$ | 1 |

In both cases $H=(S-cT)/W_0(T)$ at the given point by §1. Require every term $T^i S^j$ of

$$
 W_0(T)^J F\left(Z,\frac{S-cT}{W_0(T)}\right)
$$

to satisfy **$i+16j\ge r$**. For an odd prime dividing $U_{16}$ to exponent $e$, $S$ has valuation at least $e$, $T$ at least $e/16$, and $W_0(T)$ is a unit. The additional valuation is at least $er/16$.

At the centre the same estimate holds at 2 when relevant. At a remaining endpoint, if $2\mid U_{16}$ and $\nu_2(A)=1$, the other endpoint is divisible by 4 and its partner is a multiple of it. Hence $\nu_2(B)=1$ and discarding this prime costs at most $r/16$. If $4\mid A$, the denominator $W_0(T)$ has valuation one and clearing it costs at most $J$. Neither selected base is 2 in this last case by the valuation argument of §2. Thus the loss is at most $E_2=\max(J,r/16)$ at an endpoint and zero at the centre.

The additional factor is at least $2^{-E_2}U_{16}^{r/16}$. Consequently the combined lower bound $2^{-K}P^V$ holds with

$$
 V=n/4+19r(1+t)/320,\qquad
 K=(51/50)(n/4)+\epsilon n+(21/10)(r/16)+E_2 .
$$

For odd bases the certificates are [168 centre](upper_16_168_0.json) and [168 endpoint](upper_16_168_3.json). For one even base use [1000 centre](upper_16_1000_0.json) and [1000 endpoint](upper_16_1000_3.json). Each covers $[0.08,0.90]$.

## 4. Checking both contradictions

For each supplied polynomial $F=\sum c_{ij} Z^iH^j$ check at each interval endpoint

$$
 \Delta_{ij}=it+j(1-t)-V<0,\qquad
 \sum_{i,j}|c_{ij}|\,2^{b_0\Delta_{ij}+K}<1 .
$$

The first test is affine and the second convex. They hold throughout the interval, forcing $|F(z,h)|<2^{-K}P^V$ and thus $F(z,h)=0$. Each interval has two polynomials with nonzero resultant in $H$ having no integer root with $|Z|\ge5$. Since $|z|\ge512$, this is impossible. Applying this independently in §§2 and 3 proves (1).

The [lower checker](check_weighted.py) reads parameters $[8,M,b_0,\epsilon,z_0]$ and the [upper checker](check_upper.py) reads $[16,b_0,\epsilon,z_0]$. Each row $[l,h,[n,r,i],[n',r',j]]$ covers $[l/100000,h/100000]$. Polynomial indices begin at zero and terms are $[i,j,c_{ij}]$. The search used integer kernels of the local conditions and lattice reduction on scaled monomials. The checkers recompute orders and use the exact rational bounds and resultant tests from [check_seven.py](check_seven.py) and [check_third.py](check_third.py). No floating-point search decisions enter verification.

With Python 3, python-flint 0.9.0 and assertions enabled, run

~~~sh
python3 check_weighted.py > /tmp/check_weighted.log && diff -u check_weighted.log /tmp/check_weighted.log
python3 check_upper.py > /tmp/check_upper.log && diff -u check_upper.log /tmp/check_upper.log
~~~

[Lower log](check_weighted.log) · [Upper log](check_upper.log). For the underlying finite ranges run the reproduction commands in [SEVEN.md](SEVEN.md) and [THIRD_SUPPORT.md](THIRD_SUPPORT.md). The search programs there use GNU C++17 and GMP.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed proof and generated the certificates under Mateo's direction. Independent mathematical review is pending. The programs verify the certificate data and finite ranges. The logical reductions require mathematical review.
