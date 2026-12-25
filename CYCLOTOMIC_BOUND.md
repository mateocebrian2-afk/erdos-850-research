# Cyclotomic factors, odd degrees and a strict bound above 192/25

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers. Suppose $X_i=x+i$ and $Y_i=y+i$ have the same set of prime divisors for $0\le i\le2$. At two distinct positions suppose
$$
R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
with primes $p,q$ and positive integral exponents. Write $v=\nu_p(X_j)$, $w=\nu_q(X_i)$ and $\Lambda=\max(a/v,b/w)$.

**Proposed results.** Subject to the earlier arguments cited below,
$$
\boxed{\Lambda>192/25=7.68},\qquad
\boxed{\Lambda\le31/4\ \Longrightarrow\ a,b\ \text{both odd}.}
$$
The parity result uses only the starting information in §1 through [WINDOW.md](WINDOW.md). The numerical result also uses the order estimates and the earlier reduction of equality. Neither result treats arbitrary ratios.

## 1. Inputs and identities

Assume $\Lambda\le31/4$. We use the consequences of [WINDOW.md, §§1–5](WINDOW.md) recorded in [ORDER_BOUND.md, §1](ORDER_BOUND.md). The primes are distinct and at least 5, the degrees are coprime, $\min(a/v,b/w)>6$, and the multiplicative orders $\operatorname{ord}_p(q)$ and $\operatorname{ord}_q(p)$ exceed two. Put
$$
d_0=j-i,\qquad z=2X_j/d_0-1,\qquad h=U-R,\qquad P=R+U-2,\qquad t=\log_P |z|.
$$
Here $z,h$ are nonzero integers, and
$$
zh=P,\quad hX_j=d_0(U-1),\quad hX_i=d_0(R-1),\quad
(z+1)h=2(U-1),\quad (z-1)h=2(R-1).
$$
In particular $h$ is a unit at both primes, $p^v\mid U-1$ and $q^w\mid R-1$. We have
$$
P\ge2^{644},\quad 0.29<t\le0.9,\quad 2^{-51/50}P\le R,U\le P.
$$
Interchanging the positions negates both $z$ and $h$ and preserves $P,t$.

For the numerical bound we use [ORDER_BOUND.md, §§2–4](ORDER_BOUND.md), giving $\Lambda\ge23/3$ and, for $d_p=\operatorname{ord}_p(q)$,
$$
d_p\mid b,\qquad (b/d_p)\gcd(d_p,2)\le6.
$$
By [SECANT_BOUND.md](SECANT_BOUND.md), including its earlier dependencies, equality at $23/3$ forces $(a,b,v,w)=(23,15,3,2)$ after ordering, $P\ge2^{920}$ and $0.44<t<0.55$. We need neither the central gap nor the upper bound on $P$.

## 2. Two choices of an auxiliary integer

We write $U=\xi^D$ so that a known polynomial $g$ satisfies $p^v\mid g(\xi)$.

* **Even degree.** If either degree is even, exchange positions as necessary so that $b$ is even. Take $D=2$. Since $p$ is odd, at most one of $q^{b/2}\pm1$ is divisible by $p$. Their product is divisible by $p^v$, so there is a choice $\xi=\pm q^{b/2}$ with $p^v\mid \xi-1$. Take $g(X)=X-1$. This argument allows either sign of $\xi$.
* **Equality at $23/3$.** Take $D=15$, $\xi=q$. Now $d_p$ divides 15 and exceeds two, so it is 3, 5 or 15. Both $p$ and $q$ exceed 11 by the size bounds and the fixed degrees. The factorization
$$
X^{15}-1=(X-1)\Phi_3(X)\Phi_5(X)\Phi_{15}(X)
$$
is square-free modulo $p$ since $p\nmid15$. Exactly one factor vanishes at $q$ modulo $p$, namely $g=\Phi_{d_p}$ by the definition of the order. Consequently $p^3\mid g(q)$.

The gain is that $g$ has degree smaller than $D$. In the first local calculation we impose a divisibility by a power of this single factor.

## 3. Integer polynomial certificates

Each row specifies $g$, an interval for $t$, auxiliary primes, positive integers $n,m$ and one or more polynomials
$$
F(Z,H,X)=\sum c_{ijr} Z^i H^j X^r,\qquad c_{ijr}\in\mathbb Z.
$$
Here $i,j$ are polynomial indices. Set $I=\deg_Z F$, $J=\deg_H F$. We use two polynomial expansions
$$
A_F(X,S)=(X^D-S)^I F\left(\frac{X^D+S-2}{X^D-S}, X^D-S,X\right),
$$
$$
B_F(T,X)=(1-T)^J F\left(1-2T,\frac{X^D-1}{1-T},X\right).
$$
At $X=\xi,S=R$ the first is $h^I F(z,h,\xi)$. In the second take $X=\xi$, $T=(1-z)/2=-X_i/d_0$. Then $\nu_q(T)=w$, $1-T=X_j/d_0$ is a unit at $q$ since $q\nmid d_0$, and $B_F=(1-T)^J F(z,h,\xi)$.

**For $D=2$** the verifier checks
$$
g^{\lceil(n-31l)/4\rceil}\mid [S^l]A_F\quad(31l<n),
\qquad 8k+31r\ge m\quad\text{for every nonzero }T^kX^r\text{ in } B_F.
$$
Since $v\ge4a/31$, the valuation from $S^l$ and the factor of $g$ is at least $an/31$, including when $31l\ge n$. Also
$$
kw+rb/2\ \ge\ b(8k+31r)/62\ \ge\ bm/62.
$$
Thus any nonzero value has absolute value at least $R^{n/31}U^{m/62}$. Set $W=(2n+m)/62$ and $N=644$.

**For $D=15$** the checks are
$$
g^{\lceil(n-23l)/3\rceil}\mid [S^l]A_F\quad(23l<n),
\qquad 2k+r\ge m\quad\text{for every nonzero }T^kX^r\text{ in } B_F.
$$
The valuations are at least $n,m$, respectively, so the lower bound is $p^n q^m$. Set $W=n/23+m/15$ and $N=920$.

**Size.** In both cases the lower bound is at least $2^{-C}P^W$ for $C=51W/50$. We have $|z|=P^t$, $|h|=P^{1-t}$ and $|\xi|\le P^{1/D}$. At both endpoints of each row the verifier checks
$$
\delta_{ijr}=it+j(1-t)+r/D-W<0,\qquad
\sum |c_{ijr}|\,2^{\lceil N\delta_{ijr}+C\rceil}<1.
$$
The unrounded sum is convex in $t$, so the endpoint bounds give the needed strict inequality everywhere between them. The rounded sum itself need not be convex. Since $P\ge 2^N$, the triangle inequality forces $F(z,h,\xi)=0$ for every polynomial in the row.

**Separation.** For every listed prime $\ell$, enumerate residues $(X,H,Z)$ satisfying
$$
X\ne0,\qquad X^D-H\ne0,\qquad (Z+1)H=2(X^D-1)\pmod\ell.
$$
Zero is allowed for $H$ and $Z$. There is no common zero of the row among these triples. For $D=15$ each listed prime is smaller than both bases. For $D=2$ we use either 3 or three distinct primes, at least one of which is outside $\{p,q\}$. For that prime $(\xi,h,z)$ would give exactly such a common zero.

The [verification log](check_cyclotomic.log) covers $[0.29,0.9]$ for $D=2$ in six rows and $[0.44,0.55]$ separately for each of the three orders for $D=15$ in seven rows altogether. The upper bounds are at most $2^{-10}$. This proves the parity claim and excludes $\Lambda=23/3$.

The files [cyclotomic_2.json](cyclotomic_2.json) and [cyclotomic_15.json](cyclotomic_15.json) contain rows in the order $[d,\mathrm{lo},\mathrm{hi},\mathrm{mods},n,m,\mathrm{polys}]$, with $g=\Phi_d$, endpoints in units of $10^{-5}$ and monomials $[i,j,r,c_{ijr}]$. For $D=15$ the modulus field is a single integer. The search used integer kernels of the expansion conditions and scaled lattice reduction. The [standard-library checker](check_cyclotomic.py) expands by the binomial theorem and performs repeated monic division in $\mathbb Z[X]$. It requires no search or lattice software.

## 4. Two ranges above 23/3

We can now assume both degrees are odd. Order the positions so $a>b$. The two ranges use different thresholds to keep the finite computations small.

| Range | Upper endpoint $u/e$ | Threshold $N$ | Least possible degree attaining $\Lambda$ |
| --- | --- | ---: | ---: |
| $23/3<\Lambda\le215/28$ | $215/28$ | 5200 | 215 |
| $215/28<\Lambda\le192/25$ | $192/25$ | 6650 | 407 |

For the first line write the maximum as $c/k$. Then $1\le3c-23k\le k/28$, so $k\ge28$ and $c\ge215$. In the second line equality at $192/25$ requires an even degree. In the strict interior $28c-215k$ and $192k-25c$ are positive integers. Since $192\cdot28-215\cdot25=1$,
$$
c=192(28c-215k)+215(192k-25c)\ge407.
$$
This reasoning permits unreduced fractions.

### Large sizes, $P\ge2^N$

We apply the two-variable argument of [ORDER_BOUND.md, §3](ORDER_BOUND.md) with the new weight $u/e$. The lists [reuse_215_5200.json](reuse_215_5200.json) and [reuse_192_6650.json](reuse_192_6650.json) reference existing integer polynomials by file and zero-based index. All required inequalities are checked again at the new weights.

For each $F(Z,H)=\sum c_{ij} Z^iH^j$ with $H$-degree $J$, every term $T^k S^l$ in both substitutions
$$
(1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right)
$$
must satisfy $ek+ul\ge n$, where $n$ is recorded separately for each polynomial. For the plus sign take $T=X_j/d_0$, $S=R$, and for the minus sign take $T=-X_i/d_0$, $S=U$. In each substitution the cleared denominator is a unit at the corresponding prime. Since $v\ge ae/u$ and $w\ge be/u$, a nonzero value has size at least $(RU)^{n/u}$. With $W=2n/u$ and $C=51W/50$, this is at least $2^{-C}P^W$.

The [checker](check_strict_bound.py) verifies both expansions and the inequalities
$$
\delta_{ij}=it+j(1-t)-W<0,\qquad
\sum |c_{ij}|\,2^{N\delta_{ij}+C}<1
$$
at both endpoints, using the rational upper bounds in [check_seven.py](check_seven.py). Replacing a very negative exponent by a larger one is conservative. As in §3, convexity forces the two polynomials on each interval to vanish.

For each pair the [separation check](check_half.py) uses three distinct odd primes. For at least one of them $4RU=(2+(z-1)h)(2+(z+1)h)$ is a unit. The test excludes every such common zero modulo that prime except possibly the origin when both constant terms vanish over the integers and the linear coefficient matrix is invertible modulo the prime. In that case divide both equations by $\ell^{\min(\nu_\ell(z),\nu_\ell(h))}$ and reduce modulo $\ell$. All higher terms vanish and the normalized vector is nonzero, contradicting invertibility.

The [log](check_strict_bound.log) gives 64 intervals covering $[0.29,0.9]$ in each range, with upper bounds of $0.956$ and $0.899$, respectively.

### Finite sizes, $P<2^N$

The [finite verifier](strict_tail.cpp) finds the largest degree with $5^a<2^N$ and marks every odd $c$ up to that limit for which some $1\le k<c$ gives $c/k$ in the range. It enumerates odd coprime $a>b\ge7$ with at least one marked degree, and primes $p\ge5$ with $p^a<2^N$. The sieve limit is obtained by doubling until even the smallest marked exponent reaches the size limit at that base.

Let $g=\gcd(b,p-1)$. Since $d_p\mid g$, also $d_p/\gcd(d_p,2)$ divides $g/\gcd(g,2)$. The necessary tests are therefore
$$
g>2,\qquad (b/g)\gcd(g,2)\le6.
$$
Set $L$ equal to the bit length of $R=p^a$. From $t>0.29$ and $P\le 2^{51/50}R<2^{L+2}$ we obtain
$$
|U-R|=P^{1-t}<2^{\lceil71(L+2)/100\rceil}=M.
$$
For each remaining triple $(p,a,b)$ the program obtains an integer $s$ by taking the integer $b$-th root of $R$. It then checks both strict inequalities by exact exponentiation,
$$
s^b<R-M,\qquad (s+1)^b>R+M.
$$
Thus the interval cannot contain any positive integer $b$-th power. This last test allows arbitrary positive second bases.

| Upper endpoint | Largest degree | First powers examined | Root intervals | Survivors |
| --- | ---: | ---: | ---: | ---: |
| $215/28$ | 2239 | 9,142,240 | 3,915,108 | 0 |
| $192/25$ | 2863 | 202,749 | 47,567 | 0 |

The [finite log](strict_tail.log) and the large-size argument exclude both ranges. Together with §3 this proves the proposed strict bound under the stated inputs.

## 5. Reproduction and scope

Run from the repository root with Python 3, python-flint 0.9.0 for the two-variable check, and C++17 with GMP. Keep assertions enabled.

~~~sh
python3 check_cyclotomic.py > /tmp/cyclotomic.out
diff -u check_cyclotomic.log /tmp/cyclotomic.out
python3 check_strict_bound.py > /tmp/strict_bound.out
diff -u check_strict_bound.log /tmp/strict_bound.out
g++ -std=c++17 -O3 -Wall -Wextra strict_tail.cpp -lgmpxx -lgmp -o /tmp/strict_tail
/tmp/strict_tail > /tmp/strict_tail.out
diff -u strict_tail.log /tmp/strict_tail.out
~~~

These commands check the new steps. Earlier reductions have their own reproduction instructions. The proof does not assert existence above the bound, handle all matches, or establish a solution of Erdős #850.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument, generated the certificates and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
