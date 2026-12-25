# Two prime-power ratios, a uniform bound of 22/3 and the remaining cases up to 15/2

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

For positive starts $x<y$ set $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. Suppose the prime supports match at corresponding positions. At two distinct positions assume

$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,\qquad
 v=\nu_p(X_j),\qquad w=\nu_q(X_i),
$$

with prime bases and positive exponents. Thus $v,w\ge1$. The bases are distinct by [SEVEN.md](SEVEN.md). Write $P=R+U-2$, $D=\max(a,b)$ and $\Lambda=\max(a/v,b/w)$. At the remaining position $k$ put $A=X_k$, $B=Y_k$.

**Proposed result.** In this setting $\boxed{\Lambda\ge22/3}$. If $\Lambda\le15/2$, the following are all necessary.

* Both bases are odd. We have $15\le D\le83$, $\gcd(a,b)=1$ and $\min(a/v,b/w)>6$.
* We have $2^{315}\le P<2^{1344}$. If $D\ge51$ then $P\ge2^{918}$. Equality $\Lambda=22/3$ requires $P<2^{918}$.
* The remaining entries satisfy
$$
 \boxed{\frac{A}{\gcd(A,B^6)}\frac{B}{\gcd(B,A^{30})}>P^{1/20}.} \tag{1}
$$

In particular $\Lambda>15/2$ if either base is 2, or if both $A\mid B^6$ and $B\mid A^{30}$. The unrestricted strict inequality above $15/2$ in the two-power setting is **still open here**. The project does not reduce every solution of #850 to two prime-power ratios.

## 1. Coordinates and finite ranges

Use the proposed strict bound $\Lambda>29/4$ in [QUARTER_BOUND.md](QUARTER_BOUND.md), including its finite computations. Assume throughout that $\Lambda\le15/2$. A fraction $a/v$ in $(29/4,15/2]$ requires $v\ge2$ and $a\ge15$. If it is strictly below $22/3$, testing $1\le v\le6$ in $29v/4<a<22v/3$ gives no integer, so $v\ge7$ and $a\ge51$. Apply this to whichever fraction achieves the maximum. Thus $D\ge15$, and $D\ge51$ if $\Lambda<22/3$.

With $d=j-i$, $z=2X_j/d-1$, $h=U-R$ we have

$$
 zh=P,\quad hX_i=d(R-1),\quad hX_j=d(U-1),\quad
 2R=2+(z-1)h,\quad 2U=2+(z+1)h.
$$

By [SEVEN.md, §§1–3](SEVEN.md), $|h|\ge2$, $P/4<R,U\le P$, $R/3<U<3R$ and $\min(|z|,|h|)\ge(P/4)^{2/15}/2$. For $P\ge2^{315}$, this gives $|z|,|h|\ge512$, $R,U\ge2^{-51/50}P$ and $t=\log_P|z|\in[0.1,0.9]$.

### Odd bases

Order by $a=D\ge b$. In each row the finite searches exclude $P<2^N$ for the indicated degrees.

| $D$ | $N$ | First rows | Root intervals | Survivors |
| --- | ---: | ---: | ---: | ---: |
| 15–50 | 315 | 299312 | 4857595 | 0 |
| 51–83 | 918 | 137736 | 7820404 | 0 |
| 84 or more | 1344 | 78140 | 8348071 | 0 |

Indeed $p^a<2^N$ and the first prime is less than $2^{21},2^{18},2^{16}$ respectively. Put $g=|h|$. As $gq\le2(R-1)$, factoring the difference of powers gives

$$
 |q-R^{1/b}|\le g/R^{(b-1)/b}<2R^{1/b}/q<6.
$$

Both programs search odd integers within six of the floor of that root, allowing composite second bases. The [GMP driver](half_search.cpp) calls [seven_search.cpp](seven_search.cpp) and tests $gp\mid2(U-1)$ and $gq\mid2(R-1)$. The [Python audit](audit_half.py) calls [audit_quarter_bound.py](audit_quarter_bound.py), checks integer roots by powering, filters by $q\mid R-1$ and checks distances one and two separately. The degree cut at $N-1$ in the last row is safe since $R\ge2^a$. See the [GMP log](half_search.log) and [Python log](audit_half.log).

### Even base

Put $p=2$. The previous finite search gives $P\ge2^{2500}$, hence $a\ge2498$. We have $2^{v-1}\mid q^b-1$ and $v\ge2a/15$. For odd $b$, $\nu_2(q^b-1)=\nu_2(q-1)$. For even $b$, successive differences of squares give $\nu_2(q-1)+\nu_2(q+1)+\nu_2(b)-1$, since odd squares are 1 modulo 8. In either case
$$
 2a/15-1\le \log_2(q+1)+\log_2 b.
$$
Now $q^b<3R<2^{a+2}$, so $b<a+2$. If $b\ge8$, then $\log_2(q+1)<1+(a+2)/8$. This would imply $a/120<9/4+\log_2(a+2)$, false at 2498 and thereafter by differentiation. Thus $b\le7$.

The same six-unit root window applies. For $2498\le a<12000$ the Python audit checks all 66514 root intervals for $1\le b\le7$. It finds no candidate satisfying the two required divisibilities with $p=2$. Thus an even base requires $P\ge2^{12000}$.

## 2. Two local orders

The [exact verifier](check_half.py) uses the following rows. Only the first has a restricted interval in $t$. In the mixed row orient so that $b/w\le6$ if such a side exists.

| $N$ | $L,M$ bounding $a/v,b/w$ | Bases | Intervals | Files |
| ---: | --- | --- | ---: | --- |
| 315 | $15/2,15/2$ for $0.1\le t\le0.344$ | odd | 5 | half_315_0.json |
| 918 | $22/3,22/3$ | odd | 33 | half_918_0.json through half_918_3.json |
| 1344 | $15/2,15/2$ | odd | 50 | half_1344_0.json through half_1344_9.json |
| 12000 | $15/2,15/2$ | one even | 50 | same polynomials as 1344 |
| 315 | $15/2,6$ | odd | 18 | half_mixed_0.json |

Each row excludes $P\ge2^N$ under its hypotheses. Write $L=u/e$ in lowest terms, $m=n/e$ for a stored order numerator $n$ and $J=\deg_H F$. Require order at least $m$ in both charts

$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right),
$$

where the weight of $T^i S^j$ is $i+Lj$ for the plus sign and $i+Mj$ for the minus sign. Substituting $(T,S)=(X_j/d,R)$ or $(-X_i/d,U)$ as in [QUARTER_BOUND.md, §2](QUARTER_BOUND.md) gives, if nonzero,

$$
 |F(z,h)|\ge 2^{-\epsilon m}R^{m/L}U^{m/M},
$$

where $\epsilon$ is 1 for an even base and 0 otherwise. The factor at 2 covers a possible single lost power in $T$ for each of the first $m$ units of order, exactly as there. For $W=m/L+m/M$ and $C=(51/50)W+\epsilon m$, both ends of each certified interval satisfy

$$
 \Delta_{ij}=it+j(1-t)-W<0,\qquad
 \sum_{i,j}|c_{ij}|\,2^{N\Delta_{ij}+C}<1,\qquad F=\sum c_{ij}Z^i H^j.
 \tag{2}
$$

By linearity and convexity the tests hold throughout. The triangle inequality contradicts the nonzero lower bound, forcing the two supplied polynomials to vanish simultaneously. The three primes per pair exclude this by [QUARTER_BOUND.md, §3](QUARTER_BOUND.md). For at least one of them $4RU$ is a unit. The only possible common residue there is the origin, allowed only with both constant terms exactly zero and invertible linear parts. Dividing by the smaller common prime power in $z,h$ rules out that lift.

The even row now eliminates the even base case. The odd rows imply $P<2^{1344}$, hence $D<84$ by §1. The 918 row rules out $\Lambda\le22/3$ when $P\ge2^{918}$. A smaller $\Lambda$ would force $D\ge51$, which implies that same height, a contradiction. This proves $\Lambda\ge22/3$. The mixed row forces both normalized exponents above 6. The first row forces $t>0.344$.

## 3. Coprimality and the size of the residual list

If $g=\gcd(a,b)\ge3$, the difference of distinct $g$th powers gives $|h|\ge(P/4)^{2/3}$ by factoring out the difference of the bases. Hence $t\le1/3+4/(3\cdot315)<0.344$.

If both exponents are even write $R=C^2$, $U=E^2$ with $C,E$ odd and assume $E>C$ by swapping the positions if necessary. Put $s=E+C$, $l=E-C$. Since $h=sl$ divides $2(C^2-1)$, reduction of $8(C^2-1)$ modulo $s$ gives $s\mid2(l^2-4)$. If $l\ne2$, then $s\le2l^2$ and
$$
 |h|\ge s^{3/2}/\sqrt 2\ge (P/4)^{3/4}/\sqrt 2,
$$
so $t\le1/4+2/315$. If $l=2$, then $q\mid C^2-1$ and $q\mid C+2$ force $q\mid3$. Likewise $p\mid E^2-1$ and $p\mid E-2$ force $p\mid3$, contradicting distinctness. This proves coprimality.

After ordering by $a>b$ there are at most **479 exponent pairs** and **827 quadruples** $(a,b,v,w)$ left by these necessary numerical conditions. The following counts them without attempting to enumerate the prime bases.

~~~python
from math import gcd
from fractions import Fraction as Q
choices = [(a,v) for a in range(7,84) for v in range(1,14) if 6*v<a and 2*a<=15*v]
S = [(a,b,v,w) for a,v in choices for b,w in choices
     if a>b and gcd(a,b)==1 and (max(Q(a,v),Q(b,w))>Q(22,3)
     or (a<51 and max(Q(a,v),Q(b,w))==Q(22,3)))]
assert len(S)==827 and len({(a,b) for a,b,v,w in S})==479
~~~

For each pair the height bound gives $p<2^{1344/a}$ and $q<2^{1344/b}$. Even a single such search can be enormous. The list is an upper bound on the remaining parameter choices, with no assertion of realizability.

## 4. A stronger simultaneous restriction at the third position

We now prove (1) for the residual range. Assume its left side is at most $P^{1/20}$. Use the orientation of [JOINT_CHANGES.md](JOINT_CHANGES.md). If $k=1$ take $j=2,i=0$ and $z_0=0$. Otherwise take $i=1$ and $z_0=3$. In either case $z_0=(i+j-2k)/d$. In the third chart take

| Position $k$ | $T$ | $S$ | $Z$ | $W_0$ | $c$ |
| --- | --- | --- | --- | --- | ---: |
| Centre | $A$ | $2B$ | $T$ | $T^2-1$ | 2 |
| Endpoint | $dA$ | $dB$ | $2T+3$ | $(T+1)(T+2)$ | 1 |

Thus $H=(S-cT)/W_0=h$ since $hX_i X_j=d(B-A)$. At the centre $A=|z|$. At an endpoint $A\ge 2^{-51/50}|z|$. Also $B\ge2^{-21/10}P^{1+t}$, directly from $4B/d=2(z-z_0)+(z^2-1)h$ and $|z|\ge512$.

Let $K=\gcd(A,B^6)$, $V=\gcd(B,A^{30})$. For every term $T^i S^j$ of $W_0^J F(Z,(S-cT)/W_0)$ require

$$
 6i+j\ge r,\quad i+30j\ge s,\quad
 \xi=(30r-s)/179\ge0,\quad\psi=(6s-r)/179\ge0.
$$

At each common prime put $e=\nu_\ell(K)$, $f=\nu_\ell(V)$. The defining minima give $e\le6f$, $f\le30e$, so

$$
 ie+jf=\frac{30e-f}{179}(6i+j)+\frac{6f-e}{179}(i+30j)
 \ge \xi e+\psi f.
$$

All odd common primes differ from $p,q$ and are units in the denominator in the sense that $\ell\nmid W_0$. At the centre the denominator is also odd when $2\mid A$. For a remaining endpoint with $\nu_2(A)=1$, the opposite endpoint is divisible by 4 and its ratio is integral. Thus $\nu_2(B)=1$ and ignoring 2 costs at most $\xi+\psi$. If $4\mid A$ at an endpoint, $\nu_2(W_0)=1$ and clearing the denominator costs $J$. Put $E_2=0$ at the centre and $E_2=\max(J,\xi+\psi)$ at an endpoint.

The additional factor for a nonzero evaluation is at least $2^{-E_2}K^\xi V^\psi$. Our contrary assumption gives $K^\xi V^\psi\ge A^\xi B^\psi P^{-\max(\xi,\psi)/20}$. In these certificates $n$ denotes the actual local order required in both selected charts with $L=M=15/2$. Consequently (2) applies with $N=315$ and
$$
 W=4n/15+t\xi+(1+t)\psi-\max(\xi,\psi)/20,\qquad
 C=(51/50)(4n/15)+(21/10)\psi+E_2+\mathbf1_{z_0=3}(51/50)\xi.
$$

The [verifier](check_faces.py) checks (2) with these affine exponents. Each interval therefore forces two simultaneous zeros. The next step excludes them even when both cleared polynomials vanish to high order at the third point.

## 5. Three primes with a singular common residue

For each supplied pair choose the three distinct odd primes in its row. At least one $\ell$ is outside $\{p,q\}$. For that prime the point must satisfy both tests

$$
 (2+(z-1)h)(2+(z+1)h)\ne0\bmod\ell,\qquad
 z-z_0\equiv0\pmod\ell\iff 2(z-z_0)+(z^2-1)h\equiv0\pmod\ell .
$$

Indeed the two expressions in the equivalence represent $2A/d$ and $4B/d$. The equivalence uses matching prime supports. Enumeration rules out every common residue satisfying the tests except possibly $(z_0,0)$.

At this residue $T,S$ have positive finite valuations $\alpha,\beta$. In each cleared third-chart polynomial take the terms minimizing $i+\rho j$ for $\rho=\beta/\alpha$. Divide its vanishing equation by $\ell^{\min(\alpha i+\beta j)}$ and reduce modulo $\ell$. These minimal terms must vanish on the same pair of units $(T/\ell^\alpha,S/\ell^\beta)$ for both polynomials. **The minimization uses the integer support before reduction**, so it remains necessary if some coefficients vanish modulo $\ell$.

Only coordinatewise minimal terms can contribute. For each polynomial the verifier keeps those terms, takes every positive crossing of their affine weights, and tests all crossings plus a sample in every intervening or exterior open interval. The minimizing sets are constant on each such interval. At every test the two initial forms have no common zero on the nonzero residue pairs. This contradicts the required lift and proves (1).

In particular at least one prime has $\nu_\ell(A)>6\nu_\ell(B)$ **or** $\nu_\ell(B)>30\nu_\ell(A)$. The proof does not force both strengthened changes. It also does not rule out the large excess in (1).

## 6. Reproduction

Run the earlier commands in [QUARTER_BOUND.md](QUARTER_BOUND.md) for the input bound and even-base search. The new checks use Python 3, python-flint 0.9.0, enabled assertions and C++17 with GMP. The two polynomial verifiers check supplied integer data independently of the polynomial search. They use the rational upper bounds from [check_seven.py](check_seven.py). Replacing a very negative exponent by the larger value $-\operatorname{bitlength}(|c_{ij}|)-50$ only raises its bound.

All terms are $[i,j,c_{ij}]$. Rows give endpoints in units of $10^{-5}$, two polynomial records and three primes. Indices start at zero in each file. In §2 a record is $[n,\mathrm{index}]$, with parameters $[u,e,N,0]$ for the original odd row and an additional 6 in the mixed file. In §§4–5 a record is $[n,r,s,\mathrm{index}]$, with parameters $[6,30,315,5,z_0]$ where 5 means a five-percent exponent. The [centre data](faces_0.json) use 13 intervals and the [endpoint data](faces_3.json) use 15. See the [two-order log](check_half.log) and [third-position log](check_faces.log).

~~~sh
python3 check_half.py > /tmp/check_half.log && diff -u check_half.log /tmp/check_half.log
python3 check_faces.py > /tmp/check_faces.log && diff -u check_faces.log /tmp/check_faces.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all half_search.cpp -lgmpxx -lgmp -o /tmp/half_search
/tmp/half_search > /tmp/half_search.log && diff -u half_search.log /tmp/half_search.log
python3 audit_half.py > /tmp/audit_half.log && diff -u audit_half.log /tmp/audit_half.log
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument, generated the certificates and ran the checks under Mateo's direction. Independent mathematical review is pending.
