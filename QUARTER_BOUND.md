# Two prime-power ratios force a normalized exponent above 29/4

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ put $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Assume matching prime supports at corresponding positions. At distinct positions suppose

$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\qquad w=\nu_q(X_i),
$$

with positive exponents and prime bases. Then $v,w\ge1$ and the primes are distinct, since a common base would force both upper endpoints to be multiples of four.

**Proposed theorem.** With both bases variable and no additional hypothesis on the remaining ratio,

$$
 \boxed{\Lambda=\max(a/v,b/w)>29/4.}
$$

This strengthens the proposed bound of 7 in [SEVEN.md](SEVEN.md), which we use. The argument does not use any of the later asymptotic or third-gcd estimates. [A companion note](JOINT_CHANGES.md) treats the part of the interval up to 8 where the third multiplicity changes can be controlled simultaneously.

## 1. Discreteness and coordinates

Suppose $\Lambda\le29/4$. By the earlier exclusion $\Lambda>7$. If $a/v>7$, then $1\le a-7v\le v/4$, so $v\ge4$ and $a\ge29$. The other side is identical. Thus $D=\max(a,b)\ge29$. This step makes it possible to start the finite search at degree 29.

Use $d=j-i$, $h=U-R$, $z=2X_j/d-1$, $P=zh=R+U-2$. As in [SEVEN.md, §1](SEVEN.md),

$$
 hX_i=d(R-1),\qquad hX_j=d(U-1),\qquad
 2R=2+(z-1)h,\qquad 2U=2+(z+1)h.
$$

The integers $z,h$ have the same sign, $P/4<R,U\le P$ and $|h|\ge2$ by the consecutive-ratio exclusion there. Let $L=29/4$. The estimate in §3 there gives

$$
 \min(|z|,|h|)\ge(P/4)^{1/L}/2.
$$

Indeed $|z|\ge X_j/2$ and $p^v\ge R^{1/L}$. For the estimate on $h$ orient so $h>0$ and use $h-1=U-1-R$, which is nonzero and divisible by $p^{\min(a,v)}$ up to one factor of 2.

## 2. Two certificate ranges

| Bases | Bit cutoff $B$ | $\epsilon$ | Data | Intervals |
| --- | ---: | ---: | --- | ---: |
| Both odd | 609 | 0 | [first](quarter_609_0.json), [second](quarter_609_1.json) | 30 |
| One even | 2500 | 1 | [data](quarter_2500.json) | 19 |

Assume $P\ge2^B$ in the applicable row. Then $|z|,|h|\ge512$, $R,U\ge(511/1024)P>2^{-51/50}P$ and $t=\log_P|z|\in[0.1,0.9]$.

For an integer polynomial $F(Z,H)$ let $J=\deg_H F$. In both expansions with simultaneous signs

$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right)
$$

require all nonzero terms $T^i S^j$ to satisfy $4i+29j\ge n$. Thus in the convention of [SEVEN.md, §2](SEVEN.md) the two orders are at least $n/4$, allowing quarter-integers. Its valuation argument gives, for a nonzero value,

$$
 |F(z,h)|\ge 2^{-\epsilon n/4}(RU)^{n/29}.
$$

For clarity, at an odd base $p$ take $T=X_j/d$, $S=R$. Then $1-T$ is a unit and $iv+ja\ge an/29$. At base 2 the loss is at most $n/4$. If $v=1$ the required valuation $an/29-n/4$ is nonpositive. Otherwise $1-T$ is a unit and $\nu_2(T)\ge v-1$. For $i\le n/4$ lose at most $i$, and for $i>n/4$ use $i(v-1)\ge an/29-n/4$. The minus chart uses $T=-X_i/d$, $S=U$ at $q$.

Set $W=2n/29$ and $C=(51/50)W+\epsilon n/4$. For each supplied $F=\sum c_{ij} Z^iH^j$ the [checker](check_quarter_bound.py) verifies at both interval endpoints

$$
 \Delta_{ij}=it+j(1-t)-W<0,\qquad
 \sum_{i,j}|c_{ij}|\,2^{B\Delta_{ij}+C}<1.
$$

Linearity and convexity extend these tests through the interval. The upper bound from the triangle inequality is strictly below the nonzero lower bound. Thus both polynomials supplied for an interval vanish at the same integer point $(z,h)$.

## 3. Separating by three small primes

This avoids large integer resultants. For each pair $F,G$ the certificate gives three distinct odd primes. For each prime $\ell$ the checker enumerates all residues $(z,h)$ with

$$
 (2+(z-1)h)(2+(z+1)h)\not\equiv0\pmod\ell .
$$

It verifies that there is no simultaneous zero in these residues, except possibly the origin. If the origin occurs, both constant coefficients must be **exactly zero over the integers** and the determinant of their linear parts must be a unit modulo $\ell$.

At least one of the three primes differs from both $p,q$. For that prime the actual point is in the tested set since the product is $4RU$. In the exceptional origin case, let $m=\min(\nu_\ell(z),\nu_\ell(h))\ge1$. Divide both vanishing equations by $\ell^m$ and reduce modulo $\ell$. All terms of degree at least two disappear. The invertible linear parts force both $z/\ell^m$ and $h/\ell^m$ to vanish modulo $\ell$, a contradiction. This proves $P<2^B$.

## 4. Finite computation

For odd bases place the larger exponent first. The first prime is less than $2^{609/29}=2^{21}$, and $29\le a\le608$, $1\le b\le a$. For one even base place 2 first and allow $1\le a,b\le2499$. In each case $q$ is odd. With $g=|U-R|$, the identities give $g\le2(R-1)/q$. Also $R/3<U<3R$. Factoring the difference of powers gives

$$
 |q-R^{1/b}|\le g/R^{(b-1)/b}<2R^{1/b}/q<6.
$$

Thus it suffices to check odd integers within six of the floor of the root. Both searches allow composite second bases as well. The [GMP driver](quarter_search.cpp) calls [the earlier routine](seven_search.cpp) and requires $gp\mid2(U-1)$ and $gq\mid2(R-1)$. The [Python audit](audit_quarter_bound.py) uses the degree-first generator in [audit_cross.py](audit_cross.py), verifies each integer root by two power comparisons, filters by $q\mid R-1$ and tests distances one and two separately. The programs use the same analytic reduction and different filters.

| $B$ | First rows | [GMP tests](quarter_search.log) | [Python tests](audit_quarter_bound.log) | Survivors in either |
| ---: | ---: | ---: | ---: | ---: |
| 609 | 491,007 | 100,687,459 | 36,432 | 0 |
| 2500 | 2,499 | 2,430,459 | 35,472 | 0 |

This finishes the proposed exclusion including equality at $29/4$.

## Reproduction

The data use parameters $[29,4,B,\epsilon]$ and rows $[l,r,[n,i],[n',j],\mathrm{primes}]$ for the interval $[l/100000,r/100000]$. Polynomial indices start at zero within each file. A term is $[i,j,c_{ij}]$. The search used parity, integer kernels and scaled lattice reduction. The verifier checks the supplied integers independently of the search and uses the exact rational upper bounds in [check_seven.py](check_seven.py). See the [verification log](check_quarter_bound.log).

Use Python 3 with python-flint 0.9.0, assertions enabled, and GNU C++17 with GMP. Run the earlier commands in [SEVEN.md](SEVEN.md) for the initial exclusion.

~~~sh
python3 check_quarter_bound.py > /tmp/check_quarter_bound.log && diff -u check_quarter_bound.log /tmp/check_quarter_bound.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all quarter_search.cpp -lgmpxx -lgmp -o /tmp/quarter_search
/tmp/quarter_search > /tmp/quarter_search.log && diff -u quarter_search.log /tmp/quarter_search.log
python3 audit_quarter_bound.py > /tmp/audit_quarter_bound.log && diff -u audit_quarter_bound.log /tmp/audit_quarter_bound.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed proof and generated the certificates under Mateo's direction. Independent mathematical review is pending. The unrestricted strict bound above 8 and the general problem remain open.
