# A strict bound above 100/13 and the remaining fifth-root window

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers, with $X_i=x+i$ and $Y_i=y+i$ having the same set of prime divisors for $0\le i\le2$. At two distinct positions let
$$
R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
for primes $p,q$ and positive integral exponents. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$ and $\Lambda=\max(a/v,b/w)$.

**Proposed results, subject to the earlier reductions.**
$$
\boxed{\Lambda>100/13},\qquad
\boxed{\Lambda\le31/4\ \Longrightarrow\ \gcd(ab,30)=1.}
$$
In the second statement both degrees are individually prime to 30. The results only address matches having two prime-power ratios.

## 1. Inputs

We may assume $\Lambda\le31/4$. We use [FULL_ORDERS.md](FULL_ORDERS.md) and its dependencies. The primes are distinct, $a,b$ are coprime, $\gcd(ab,6)=1$, $\min(a/v,b/w)>6$, and $\Lambda>269/35$. We have $\operatorname{ord}_p(q)=b$ and $\operatorname{ord}_q(p)=a$, hence $2b\mid p-1$ and $2a\mid q-1$. In particular both primes exceed 13 since both degrees are at least 7.

Write $d_0=j-i$, $z=2X_j/d_0-1$, $h=U-R$, $P=R+U-2$ and $t=\log_P|z|$. Then $z,h$ are nonzero integers and
$$
zh=P,\quad (z+1)h=2(U-1),\quad (z-1)h=2(R-1),\quad
hX_j=d_0(U-1),\quad hX_i=d_0(R-1).
$$
We have $P\ge 2^{644}$, $0.29<t\le0.9$, $2^{-51/50}P\le R,U\le P$, and $p^v\mid U-1$, $q^w\mid R-1$. Exchanging the positions negates $z,h$ and leaves $P,t$ unchanged. If $5\mid ab$, the previous certificates force $0.36578<t<0.63111$.

## 2. A strict bound above 100/13

Suppose $269/35<\Lambda\le100/13$. Order the positions by $a>b$. If the maximum is $c/k$, then $c$ is odd and prime to 3. It satisfies $c\ge223$. For example, if $c\le222$ then $k\le28$ and the following elementary enumeration is empty.

~~~python
assert not [(c,k) for k in range(1,29) for c in range(7,223,2)
            if c%3 and 269*k < 35*c and 13*c <= 100*k]
~~~

### Large sizes

Take $N=5352=24\cdot223$. For $P\ge2^N$ use the same local argument as [CYCLOTOMIC_BOUND.md, §4](CYCLOTOMIC_BOUND.md) at the new weight $100/13$. The [interval list](reuse_100_5352.json) covers $[0.29,0.9]$ in 80 consecutive closed intervals. Each row gives the endpoints in units of $10^{-5}$, two triples of threshold, file and zero-based polynomial index, and three distinct auxiliary primes. We add 85 integer polynomials and recheck all reused coefficients directly at the new weight.

For each $F(Z,H)=\sum c_{ij} Z^i H^j$, let $J=\deg_H F$. In both
$$
(1-T)^J F\left(\pm(2T-1),\,\pm\frac{1-S}{1-T}\right)
$$
the [verifier](check_strict_bound.py) checks $13k+100l\ge n$ for every nonzero term $T^k S^l$. For the plus sign take $T=X_j/d_0$, $S=R$, and for the minus sign take $T=-X_i/d_0$, $S=U$. The cleared factors are units at the relevant prime. Since $v\ge13a/100$ and $w\ge13b/100$, the respective valuations are at least $an/100$ and $bn/100$. A nonzero value therefore has size at least $(RU)^{n/100}\ge2^{-C}P^W$, where $W=2n/100$ and $C=51W/50$.

At each endpoint the verifier checks
$$
\delta_{ij}=it+j(1-t)-W<0,\qquad
\sum |c_{ij}|\,2^{N\delta_{ij}+C}<1.
$$
The [log](check_hundred.log) gives an upper bound of 0.963. The individual exponents are affine and the sum is convex. Hence the triangle inequality forces both polynomials in a row to vanish throughout its interval.

At least one listed prime $\ell$ is outside $\{p,q\}$. The [modular check](check_half.py) excludes every common zero modulo $\ell$ with $(2+(z-1)h)(2+(z+1)h)=4RU$ a unit, except possibly the origin when the constants vanish over the integers and the linear coefficient matrix is invertible modulo $\ell$. In that case divide both equations by $\ell^{\min(\nu_\ell(z),\nu_\ell(h))}$ before reduction to get an impossible nonzero vector in the kernel.

### Finite sizes

For $P<2^{5352}$ the [finite checker](hundred_tail.cpp) marks all odd degrees prime to 3 attaining a ratio in the specified range with an integer denominator. The largest degree considered is 2304, from $5^a<2^{5352}$. The checker enumerates odd coprime $a>b\ge7$ prime to 3 with at least one marked degree, and primes $p\ge5$ with $p^a<2^{5352}$. The lower limit $a\ge223$ implies $p<2^{24}$. We require $2b\mid p-1$.

For each remaining triple $(p,a,b)$ let $L$ be the bit length of $R=p^a$. Then
$$
|U-R|=P^{1-t}<2^{\lceil71(L+2)/100\rceil}=M
$$
since $P\le2^{51/50}R<2^{L+2}$. With $s=\lfloor R^{1/b}\rfloor$, the checker verifies by exact exponentiation
$$
s^b<R-M,\qquad (s+1)^b>R+M.
$$
This excludes every positive integer second base. The [finite log](hundred_tail.log) records 6,426,975 first powers and 1,484,419 root intervals with no survivors. Together with the large sizes this proves the proposed strict bound.

## 3. Size thresholds for fifth powers

Suppose now that $5\mid ab$. Write $A=\max(a,b)$ and let $c$ be the degree divisible by 5. There is only one because $\gcd(a,b)=1$. For any degree $d$ the corresponding valuation is at least $k_d=\lceil4d/31\rceil$. For $7\le d\le30$ one checks $13d\le100k_d$, so §2 implies $A\ge31$.

The [fifth-power sieve](fifth_tail.cpp) proves these lower bounds for $P$.

| Range of $A$ | Lower bound | Degree pairs examined | Root intervals | Survivors |
| --- | ---: | ---: | ---: | ---: |
| 31–64 | $2^{930}$ | 3 | 2,911,583 | 0 |
| 65–84 | $2^{1560}$ | 3 | 42,675 | 0 |
| 85 and higher | $2^{2040}$ | 8,800 | 769,482 | 0 |

For this computation only, keep $a>b$. For each threshold $2^N$ the search assumes $P<2^N$, so $5^a<2^N$ and $a<N$. The last range need only be searched through 2039. The degree filter requires both degrees to be prime to 6, coprime to one another and to satisfy $6k_d<d$. At least one must satisfy $13d>100k_d$, and one must be divisible by 5. These are necessary tests using the smallest possible valuation for each degree.

The program bounds $p$ by the integer $a$-th root of $2^N$, checks this cutoff by exponentiation and sieves odd primes. The largest sieve endpoint is $2^{30}$, since $930/31=30$, $1560/65=24$ and $2040/85=24$. Only $p\equiv1\bmod 2b$ need be examined. The same two strict integer inequalities as in §2 exclude every remaining root interval. See the [finite log](fifth_tail.log).

## 4. Covering the fifth-root window

From this point orient the positions so $b=c$ is divisible by 5, **regardless of which degree is larger**. The parameter $A$ and the thresholds from §3 are unchanged. The only possible multiples of 5 prime to 6 between 7 and 84 are $25,35,55,65$. The upper limits on $b/w$ given by $b/k_b$ are respectively $25/4,7,55/8,65/9$. This gives the following local weights.

| Range of $A$ | $N$ | Upper bound $u/f$ on $b/w$ | Rows | Polynomials |
| --- | ---: | ---: | ---: | ---: |
| 31–64 | 930 | $7/1$ | 24 | 31 |
| 65–84 | 1560 | $65/9$ | 23 | 26 |
| 85 and higher | 2040 | $31/4$ | 42 | 50 |

Each group separately covers the entire closed interval $[0.36578,0.63111]$. The earlier work excluded its complement within the allowed range. The split is important because the stronger weights in the first two groups compensate for the smaller lower bounds on $P$.

### Local expansions

Let $\xi=q^{b/5}$. Since $\operatorname{ord}_p(q)=b$, the order of $\xi$ modulo $p$ is 5. Hence $p\nmid \xi-1$ and
$$
p^v\mid \Phi_5(\xi)=1+\xi+\xi^2+\xi^3+\xi^4.
$$
For each polynomial $F(Z,H,X)=\sum c_{ijr} Z^iH^j X^r$, let $I=\deg_Z F$, $J=\deg_H F$. Use the polynomials
$$
A_F(X,S)=(X^5-S)^I F\left(\frac{X^5+S-2}{X^5-S}, X^5-S,X\right),
$$
$$
B_F(T,X)=(1-T)^J F\left(1-2T,\frac{X^5-1}{1-T},X\right).
$$
The [checker](check_fifth.py) uses the [integer expansion routines](check_cyclotomic.py) to verify
$$
\Phi_5(X)^{\lceil(n-31l)/4\rceil}\mid [S^l]A_F\quad(31l<n),
\qquad 5fk+ur\ge m\quad\text{for every nonzero }T^kX^r\text{ in }B_F.
$$

At $X=\xi,S=R$ the first expansion is $h^I F(z,h,\xi)$ and $h$ is a unit at $p$. Each term with $31l<n$ contributes valuation at least $al+v\lceil(n-31l)/4\rceil\ge an/31$. The remaining terms already have $al\ge an/31$.

At $X=\xi,T=(1-z)/2=-X_i/d_0$ the second expansion is $(1-T)^J F(z,h,\xi)$, where $1-T=X_j/d_0$ is a unit at $q$. Each term has valuation at $q$ at least
$$
kw+rb/5\ \ge\ b(5fk+ur)/(5u)\ \ge\ bm/(5u).
$$
A nonzero value therefore has absolute value at least $R^{n/31}U^{m/(5u)}\ge 2^{-C}P^W$, with $W=n/31+m/(5u)$ and $C=51W/50$.

### Size and separation

At both endpoints of a row the checker verifies
$$
\delta_{ijr}=it+j(1-t)+r/5-W<0,\qquad
\sum |c_{ijr}|\,2^{\lceil N\delta_{ijr}+C\rceil}<1.
$$
The unrounded sum is convex in $t$, and $|z|=P^t$, $|h|=P^{1-t}$ and $|\xi|\le P^{1/5}$. Since $P\ge2^N$, all polynomials in the row must vanish.

The row lists one prime $\ell\in\{3,5,7,11,13\}$. By §1 it differs from both bases. The checker enumerates all $(X,H,Z)$ modulo $\ell$ satisfying
$$
X\ne0,\qquad X^5-H\ne0,\qquad (Z+1)H=2(X^5-1).
$$
There is no common zero of the row under these conditions. But $(\xi,h,z)$ would provide one, contradicting the assumed fifth power. This proves $5\nmid ab$ and hence $\gcd(ab,30)=1$.

## 5. Reproduction and scope

The [fifth-root log](check_fifth.log) records the consecutive endpoints, primes, local thresholds, counts and upper bounds. The fifth-root files are grouped by $u$, then by zero-based chunk number. Rows are $[\mathrm{lo},\mathrm{hi},\ell,n,m,\mathrm{polys}]$, with endpoints scaled by $10^5$ and monomials $[i,j,r,c_{ijr}]$. The search used integer kernels and scaled lattice reduction. Verification needs only the supplied coefficients.

Run at repository root with Python 3, python-flint 0.9.0 for the two-variable test, and GNU C++17 with GMP. Keep assertions enabled.

~~~sh
python3 verify_hundred.py > /tmp/hundred.out
diff -u check_hundred.log /tmp/hundred.out
g++ -std=c++17 -O3 -Wall -Wextra hundred_tail.cpp -lgmpxx -lgmp -o /tmp/hundred_tail
/tmp/hundred_tail > /tmp/hundred_tail.out
diff -u hundred_tail.log /tmp/hundred_tail.out
g++ -std=c++17 -O3 -Wall -Wextra fifth_tail.cpp -lgmpxx -lgmp -o /tmp/fifth_tail
/tmp/fifth_tail > /tmp/fifth_tail.out
diff -u fifth_tail.log /tmp/fifth_tail.out
python3 check_fifth.py > /tmp/fifth.out
diff -u check_fifth.log /tmp/fifth.out
~~~

These checks cover the new steps. Earlier reductions have separate reproduction instructions. No existence in the remaining region or solution to the general problem is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument, generated the certificates and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
