# A proposed strict bound above 15/2 for two prime-power ratios

25 December 2026 · Erdős #850 · Computer-assisted proof for independent review

Let $x<y$ be positive integers, with $X_i=x+i$ and $Y_i=y+i$ having matching prime supports for each $0\le i\le2$. At two distinct positions suppose
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
with prime bases and positive exponents. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$ and $P=R+U-2$.

**Proposed theorem.** Under these hypotheses
$$
 \boxed{\Lambda=\max(a/v,b/w)>15/2.}
$$

The proof depends on the earlier proposed [reduction to 479 exponent pairs](HALF_BOUND.md), including its inputs. This is a partial result on #850. The argument does not establish that a general pair of matching triples would have two such ratios.

## 1. Starting information and partition

Assume $\Lambda\le15/2$. Apply [HALF_BOUND.md, §§1–3](HALF_BOUND.md). Put $d=j-i$, $z=2X_j/d-1$, $h=U-R$ and $t=\log_P |z|$. Then
$$
 zh=P,\quad hX_i=d(R-1),\quad hX_j=d(U-1),\quad
 R,U\ge 2^{-51/50}P,\quad 0.344<t\le0.9 .
$$

Both primes are odd, $|h|\ge2$, and we can order by $a>b$ with $15\le a\le83$ and $\gcd(a,b)=1$. Both $a/v,b/w$ exceed 6, so $b\ge7$. We have $\Lambda\ge22/3$ and $P\ge2^{315}$. For $a\ge51$ we have $\Lambda>22/3$ and $P\ge2^{918}$. These are only necessary conditions. In particular we need not assume any upper bound on the change of a multiplicity at the third position.

The [degree checker](check_degrees.py) enumerates $1\le v,w\le13$ (sufficient since $6v<a\le83$ and similarly for $w$) and the permitted degrees. It verifies the 827 quadruples and 479 pairs. Write $M$ for a bound on the smaller normalized exponent. Each pair gets the first applicable row.

| Selection | $M$ | $N$ | Pairs |
| --- | ---: | ---: | ---: |
| All permitted valuations for the pair give a minimum at most 7 | $7$ | 465 | 308 |
| $(a,b)=(22,15)$ | $22/3$ | 770 | 1 |
| Remaining pairs | $15/2$ | 986 | 170 |

Sections 2–3 exclude $P<2^N$ for each row. Section 4 excludes $P\ge2^N$. In particular the finite sieve alone does not exclude a degree pair at arbitrary height.

## 2. A restriction from cross-divisibility

The two position equations give
$$
 p^v\mid q^b-1,\qquad q^w\mid p^a-1.
$$
Since $R,U>P/4$, both bases exceed $a$ (use $313/50>6$ for $a\le50$ and $916/83>11$ otherwise, as lower bounds on their binary logarithms).

**Claim.** $\gcd(b,p-1)>2$. Otherwise the multiplicative order of $q$ modulo $p$ divides 2, so $q\equiv\sigma\bmod p$ for $\sigma=\pm1$ with $\sigma^b=1$. The divided difference of $X^b$ at $q,\sigma$ is congruent to $b\sigma^{b-1}$ modulo $p$, a unit. Hence $q-\sigma=Kp^v$ for an integer $K\ge1$. Consequently

$$
 \left|K^b-p^{a-bv}\right|
 \le \frac{b(q+1)^{b-1}+|h|}{p^{bv}}<\frac12.
$$

Here $(1+1/q)^{b-1}<3$, $q^b<3p^a$ and $v\ge2a/15$. For $b=7$ one has $1-2b/15-1/b=-8/105$ and for $b\ge8$ this expression is below $-1/15$. Thus the first term is at most $9b R^{-1/15}$. For the second use $|h|=P^{1-t}$ and $p^{bv}\ge R^{14/15}$ to get at most $4P^{1-0.344-14/15}$. At $P\ge2^{315}$ their sum is below $1/2$.

If $a-bv<0$, the distance to the positive integer $K^b$ is at least $1-1/p$. Otherwise equality of the integers is forced and $b\mid a$, impossible. This proves the claim. The proof uses the actual multiplicity $v$, and the filter also applies when $b$ is even.

A second useful consequence of the height and $t$ restrictions is
$$
 |q-p^{a/b}|\le |h|/R^{1-1/b}<4P^{1/7-0.344}<2^{-60}.
$$
This follows by factoring a difference of $b$th powers. In particular only the floor of $p^{a/b}$ and its successor need checking.

## 3. Finite sieve with a rigorous approximation

For $P<2^N$, $p$ lies in one of the bins $[2^s,2^{s+1})$ with
$$
 \lfloor (N_0-2)/a\rfloor\le s<\lceil N/a\rceil,
 \qquad N_0=\begin{cases}315&a<51,\\918&a\ge51.\end{cases}
$$
An empty range is intentional. The [C++ program](pair_sieve.cpp) enumerates odd primes by a segmented sieve and applies the order restriction. It uses exact integer roots directly if $s<16$. Otherwise it filters possible near-integers by an integer Taylor calculation. Here are the details to make the filter auditable.

Write $\gamma=a/b<12$, $k=\min(16,\lfloor(s+1)/2\rfloor)$, $x_0=2^k\lfloor p/2^k\rfloor$ and $d_0=p-x_0$. Use
$$
 Q=\lceil (s+1)a/b\rceil,\quad J=\left\lceil\frac{Q+40}{s-k}\right\rceil,\quad
 L=64\left\lceil\frac{k(J-1)+32}{64}\right\rceil .
$$

Expand $(x_0+d_0)^\gamma$ through degree $J-1$. The absolute binomial coefficients are at most $2^{12}$, by comparison with $\binom{12}{j}$ through $j=12$ and the decreasing absolute ratio thereafter. Since $d_0/x_0<2^{k-s}$, the omitted tail is bounded by $2^{Q+13-J(s-k)}\le2^{-27}$.

Start with $c_0=\lfloor(2^{Lb}x_0^a)^{1/b}\rfloor$, then compute
$$
 c_j=\operatorname{trunc}\left(\frac{(a-(j-1)b)c_{j-1}}{j b x_0}\right).
$$
The absolute multiplier is at most $12/2^{16}<1/2$, so each scaled coefficient is within 2 of its exact value. As $J<128$ (also checked), the total rounding error after evaluation and division by $2^L$ is less than $2J\,2^{k(J-1)-L}\le2^{-24}$.

Only the fractional part is needed. The program evaluates $\sum c_jd_0^j\bmod 2^L$ by Horner's rule on unsigned 64-bit limbs with 128-bit intermediate products. Negative coefficients are reduced by floor remainder. The accumulated errors plus $2^{-60}$ are less than $2^{-16}$. Thus the leading 16 fractional bits must be all zero or all one. The filter uses no floating-point arithmetic.

For each retained prime the exact root check tests both neighbouring integers, allows composite odd second bases, and requires $q\mid R-1$, $g=|q^b-R|\ge2$, $gp\mid2(q^b-1)$ and $gq\mid2(R-1)$. These are necessary by the position equations for either distance.

| $N$ | Pair and prime combinations after the order filter | Exact root checks | Survivors |
| ---: | ---: | ---: | ---: |
| 465 | 45,349,094 | 32,504 | 0 |
| 770 | 925,124,988 | 31,188 | 0 |
| 986 | 584,998,778 | 122,894 | 0 |
| Total | 1,555,472,860 | 186,586 | 0 |

The [sieve log](pair_sieve.log) gives $a,b$, inclusive start and exclusive stop of the bin range, the two counts and the survivor count. Primes can occur in more than one pair.

## 4. The complementary height ranges

For this section orient the positions so $b/w\le M=u/e$ in the applicable row and $a/v\le15/2$. This need not be the degree ordering. Swapping the positions negates both $z,h$ and leaves $P,t$ unchanged.

Let $F=\sum c_{ij} Z^iH^j$ be an integer polynomial of $H$-degree $J$. Use the two expansions
$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right).
$$

For the plus sign every nonzero $T^i S^j$ must have $2i+15j\ge n$. For the minus sign require $ei+uj\ge m$. The two orders can be chosen independently, including when $M$ differs from $15/2$. At $(T,S)=(X_j/d,R)$, $1-T$ is a unit at the odd prime $p$, and $iv+ja\ge an/15$. At $(-X_i/d,U)$ the corresponding inequality is $iw+jb\ge bm/u$. Distinctness of $p,q$ therefore gives
$$
 |F(z,h)|\ge R^{n/15} U^{m/u}\ge 2^{-C}P^W,\qquad
 W=n/15+m/u,\quad C=(51/50)W
$$
if the value is nonzero.

The [exact checker](check_degree_orders.py) verifies both expansions and tests both inequalities at the endpoints of every interval.
$$
 \Delta_{ij}=it+j(1-t)-W<0,\qquad
 \sum_{i,j}|c_{ij}|\,2^{N\Delta_{ij}+C}<1.
$$
The first test extends by linearity and the second by convexity. For $P\ge2^N$ the triangle inequality forces both supplied polynomials to vanish at the same point. The [three-prime check](check_half.py) excludes this as in [QUARTER_BOUND.md, §3](QUARTER_BOUND.md). At least one prime is outside $\{p,q\}$. In the residue set where $4RU$ is a unit there is no common zero except possibly the origin, which is accepted only with exactly zero constant terms and a unit determinant of the linear parts. In the latter case dividing by $\ell^{\min(\nu_\ell(z),\nu_\ell(h))}$ before reduction contradicts invertibility.

| $N$ | Intervals covering $[0.344,0.9]$ | Polynomial entries | Upper bound on sums | Data files |
| ---: | ---: | ---: | ---: | --- |
| 465 | 32 | 64 | 0.989 | degree_465_0.json through degree_465_5.json |
| 770 | 65 | 128 | 0.986 | degree_770_0.json through degree_770_16.json |
| 986 | 52 | 104 | 0.982 | degree_986_0.json through degree_986_9.json |

This contradicts every remaining row, including equality at $15/2$. The numerical part of this step requires only the two selected positions once the reduction in §1 is available. The earlier third-position excess inequality need not be assumed to fail. We next use the degree consequence of the new bound to strengthen that direction.

## 5. A simultaneous multiplicity consequence below 8

At the remaining position $k$ write $A=X_k$, $B=Y_k$. **If $\Lambda<8$, then**
$$
 \boxed{\frac{A}{\gcd(A,B^4)}\frac{B}{\gcd(B,A^{20})}>P^{3/20}.}
$$
This strengthens the exponent $1/100$ in [JOINT_CHANGES.md](JOINT_CHANGES.md) on the open range below 8. It does not assert the stronger exponent at 8.

Indeed $15/2<\Lambda<8$. The denominator of the maximizing normalized exponent must be at least 3, since neither $(7.5,8)$ nor $(15,16)$ contains an integer. The larger degree is at least 23. For odd bases the [additional finite search](excess_search.py) at $N=368$ uses the six-unit root window of [HALF_BOUND.md, §1](HALF_BOUND.md), with larger degree first. It leaves no survivors in 685258 root intervals, so $P\ge2^{368}$. For one even base the unrestricted even-base search of [QUARTER_BOUND.md, §4](QUARTER_BOUND.md) gives $P\ge2^{2500}$.

We apply the joint valuation argument of [JOINT_CHANGES.md, §§1–3](JOINT_CHANGES.md) with the singular residue check of [HALF_BOUND.md, §5](HALF_BOUND.md). For clarity, write $K=\gcd(A,B^4)$, $V=\gcd(B,A^{20})$. In the cleared third chart of [HALF_BOUND.md, §4](HALF_BOUND.md) impose $4i+j\ge r$ and $i+20j\ge s$ on every term. Put
$$
 \xi=(20r-s)/79,\qquad\psi=(4s-r)/79,
$$
both nonnegative. At any common prime the valuations $e_1,f_1$ of $K,V$ satisfy $e_1\le4f_1$ and $f_1\le20e_1$. Thus
$$
 ie_1+jf_1=\frac{20e_1-f_1}{79}(4i+j)+\frac{4f_1-e_1}{79}(i+20j)
 \ge \xi e_1+\psi f_1.
$$
This counts each common prime once. The additional factor on a nonzero evaluation is at least $2^{-E_2}K^\xi V^\psi$ where $E_2=0$ at the centre and $E_2=\max(J,\xi+\psi)$ at an endpoint, by the same denominator and overlap analysis as in that joint argument.

If the claimed product were at most $P^{3/20}$, then $K^\xi V^\psi\ge A^\xi B^\psi P^{-(3/20)\max(\xi,\psi)}$. Impose order $n$ at weight 8 in each selected chart. In the endpoint tests of §4 use the affine exponent and constant
$$
 W=n/4+t\xi+(1+t)\psi-(3/20)\max(\xi,\psi),
$$
$$
 C=(51/50)(n/4)+\epsilon n+(21/10)\psi+E_2+\mathbf1_{k\ne1}(51/50)\xi
$$
with $\epsilon=1$ for an even base and 0 otherwise. These follow from the same size bounds on $A,B$ as in [JOINT_CHANGES.md](JOINT_CHANGES.md). The [excess checker](check_excess.py) covers $[0.1,0.9]$ for both placements at each height. It rules out common zeros by testing the support equivalence at each auxiliary prime and the initial forms in the third chart for every possible positive ratio of valuations, as implemented in [check_faces.py](check_faces.py). The four files use 33 intervals in total. This proves the claimed product bound. It forces at least one of the two kinds of excess, without forcing both.

## 6. Reproduction and limits

Use Python 3 with python-flint 0.9.0, assertions enabled, and 64-bit GNU C++17 with GMP. Run the prior commands in [HALF_BOUND.md](HALF_BOUND.md) for the input results. The supplied polynomials were found with integer kernels and scaled lattice reduction. Verification checks the actual coefficients, orders and rational size bounds independently of that search. The log bounds are rounded up. As in the preceding verifier, clamping extremely negative exponents from below can only raise the tested sums.

Files in §4 give parameters $[15,2,u,e,N]$. Rows give two endpoints in units of $10^{-5}$, two records $[n,m,\mathrm{index}]$ and three primes. Each polynomial is a list of $[i,j,c_{ij}]$ with indices local to its file and starting at zero. The four excess files use $[4,20,N,15,z_0]$ with $z_0=0$ for the centre and 3 for an endpoint. Their records are $[n,r,s,\mathrm{index}]$. See the [order log](check_degree_orders.log), [degree totals](check_degrees.log), [sample audit](audit_pair_sieve.log), [additional search](excess_search.log) and [excess checks](check_excess.log).

~~~sh
python3 check_degrees.py > /tmp/check_degrees.log && diff -u check_degrees.log /tmp/check_degrees.log
python3 check_degrees.py --input > /tmp/degree-pairs.txt
g++ -std=c++17 -O3 -Wall -Wextra pair_sieve.cpp -lgmpxx -lgmp -o /tmp/pair_sieve
/tmp/pair_sieve < /tmp/degree-pairs.txt > /tmp/pair_sieve.log && diff -u pair_sieve.log /tmp/pair_sieve.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit_pair_sieve.cpp -lgmpxx -lgmp -o /tmp/audit_pair_sieve
/tmp/audit_pair_sieve < /tmp/degree-pairs.txt > /tmp/audit_pair_sieve.log && diff -u audit_pair_sieve.log /tmp/audit_pair_sieve.log
python3 check_degree_orders.py > /tmp/check_degree_orders.log && diff -u check_degree_orders.log /tmp/check_degree_orders.log
python3 excess_search.py > /tmp/excess_search.log && diff -u excess_search.log /tmp/excess_search.log
python3 check_excess.py > /tmp/check_excess.log && diff -u check_excess.log /tmp/check_excess.log
~~~

The sample audit tests 4965 points against 64-bit fractional roots. It is a check of the implementation, with coverage of the full sieve relying on the error analysis and enumeration in §3. The supplementary inequality is not required by the proof of the strict bound. OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo's direction. Independent mathematical review is pending. The unrestricted bound above 8 and the general problem remain open in this work.
