# Cubes, fifth powers and exact orders in the two-ratio problem

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers. Suppose $X_i=x+i$ and $Y_i=y+i$ have the same set of prime divisors for $0\le i\le2$. At two distinct positions let
$$
R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
for primes $p,q$ and positive integral exponents. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$ and $\Lambda=\max(a/v,b/w)$.

**Proposed results, subject to the earlier reductions.** We obtain
$$
\boxed{\Lambda>269/35}.
$$
Throughout $\Lambda\le31/4$ we also obtain
$$
\boxed{\gcd(ab,6)=1,\qquad \operatorname{ord}_p(q)=b,\qquad \operatorname{ord}_q(p)=a.}
$$
In particular $p\equiv1\pmod{2b}$ and $q\equiv1\pmod{2a}$. If $5\mid ab$, then $0.36578<t<0.63111$ in the notation below. The [subsequent argument](HUNDRED_BOUND.md) excludes this remaining window. These claims concern two prime-power ratios, not all pairs in problem #850.

## 1. Inputs

We can suppose $\Lambda\le31/4$. We use [WINDOW.md](WINDOW.md), [ORDER_BOUND.md, §§1–2](ORDER_BOUND.md) and [CYCLOTOMIC_BOUND.md](CYCLOTOMIC_BOUND.md), including their dependencies. In particular $p,q$ are distinct primes at least 5, $a,b$ are odd and coprime, $\min(a/v,b/w)>6$ and $\Lambda>192/25$.

Write $d_0=j-i$, $z=2X_j/d_0-1$, $h=U-R$, $P=R+U-2$ and $t=\log_P |z|$. Then $z,h$ are nonzero integers and
$$
zh=P,\quad (z+1)h=2(U-1),\quad (z-1)h=2(R-1),\quad
hX_j=d_0(U-1),\quad hX_i=d_0(R-1).
$$
We have $P\ge2^{644}$, $0.29<t\le0.9$ and $2^{-51/50}P\le R,U\le P$. Interchanging positions changes the signs of both $z$ and $h$ and leaves $t$ unchanged. Since $p,q\nmid d_0$ and $h$ is a unit at both primes,
$$
\nu_p(U-1)=v,\qquad \nu_q(R-1)=w.
$$
Write $d_p=\operatorname{ord}_p(q)$ and $d_q=\operatorname{ord}_q(p)$. Then $d_p\mid b$, $d_q\mid a$, both orders exceed two, and $b/d_p,a/d_q\le6$. Neither prime can be 5 since its corresponding order would be odd and divide 4.

## 2. Extracting a cube or a fifth power

If $D=3$ or $5$ divides either degree, orient the positions so $D\mid b$. Write $\xi=q^{b/D}$, so $U=\xi^D$. The order $d$ of $\xi$ modulo $p$ is 1 or $D$. Since $p\nmid D$, the two factors
$$
X^D-1=(X-1)(1+X+\dots+X^{D-1})=\Phi_1(X)\Phi_D(X)
$$
cannot both vanish modulo $p$ at $\xi$. Thus $p^v\mid \Phi_d(\xi)$. In particular the linear factor applies only when $\xi\equiv1\bmod p$.

Here are the verified exclusions. The interval in each row is closed. For $D=d=5$ the two disjoint pieces are recorded separately.

| $D$ | $d$ | Excluded $t$ | Certificate rows |
| ---: | ---: | --- | ---: |
| 3 | 1 | $[0.29,0.9]$ | 6 |
| 3 | 3 | $[0.29,0.9]$ | 20 |
| 5 | 1 | $[0.29,0.9]$ | 3 |
| 5 | 5 | $[0.29,0.36578]$ | 6 |
| 5 | 5 | $[0.63111,0.9]$ | 8 |

### The two local checks

Use the integer polynomials $F(Z,H,X)=\sum c_{ijr}Z^iH^j X^r$ listed in [cyclotomic_3.json](cyclotomic_3.json) and [cyclotomic_5.json](cyclotomic_5.json). Each row is $[d,\mathrm{lo},\mathrm{hi},\mathrm{mods},n,m,\mathrm{polys}]$, with endpoints in units of $10^{-5}$ and terms $[i,j,r,c_{ijr}]$. Let $I=\deg_Z F$, $J=\deg_H F$. Use the expansions of [CYCLOTOMIC_BOUND.md, §3](CYCLOTOMIC_BOUND.md)
$$
A_F(X,S)=(X^D-S)^I F\left(\frac{X^D+S-2}{X^D-S}, X^D-S,X\right),
$$
$$
B_F(T,X)=(1-T)^J F\left(1-2T,\frac{X^D-1}{1-T},X\right).
$$
The [checker](check_odd.py) uses the [integer expansion routines](check_cyclotomic.py) to verify
$$
\Phi_d(X)^{\lceil(n-31l)/4\rceil}\mid [S^l]A_F\quad(31l<n),
\qquad 4Dk+31r\ge m\quad\text{for all nonzero terms }T^kX^r\text{ in } B_F.
$$

At $X=\xi,S=R$, $A_F=h^I F(z,h,\xi)$. Each term with $31l<n$ has valuation at $p$ at least $al+v\lceil(n-31l)/4\rceil\ge an/31$ by $v\ge4a/31$. The remaining terms already have $al\ge an/31$.

At $X=\xi,T=(1-z)/2=-X_i/d_0$, $1-T=X_j/d_0$ is a unit at $q$ and $B_F=(1-T)^J F(z,h,\xi)$. Each term has valuation at $q$ at least
$$
kw+rb/D\ge b(4Dk+31r)/(31D)\ge bm/(31D).
$$
Thus any nonzero value has absolute value at least $R^{n/31}U^{m/(31D)}\ge 2^{-C}P^W$, with $W=(Dn+m)/(31D)$ and $C=51W/50$.

### Size and modular separation

At both endpoints of each interval we check
$$
\delta_{ijr}=it+j(1-t)+r/D-W<0,\qquad
\sum |c_{ijr}|\,2^{\lceil644\delta_{ijr}+C\rceil}<1.
$$
The sum before rounding is convex in $t$, and each exponent is affine. Since $P\ge2^{644}$ and $|\xi|\le P^{1/D}$, the triangle inequality forces every listed polynomial in the row to vanish at $(z,h,\xi)$.

For each listed prime $\ell$ the checker enumerates all residues $(X,H,Z)$ with
$$
X\ne0,\qquad X^D-H\ne0,\qquad (Z+1)H=2(X^D-1)\pmod\ell.
$$
The row has no common zero among them. Either $\ell=3$ or at least one of three distinct listed primes is outside $\{p,q\}$. For that prime $(\xi,h,z)$ would be an admissible common zero. This proves the exclusions. The [log](check_full_orders.log) verifies 43 polynomials for cubes and 23 for fifth powers. The search used integer kernels and scaled lattice reduction. Verification only uses the supplied integer coefficients.

## 3. Exact orders and valuations

Both possible orders in the cubic case are excluded. Hence $3\nmid ab$ and, by the earlier parity result, $\gcd(ab,6)=1$. The positive integer $b/d_p$ is at most 6 and prime to 6, so it is 1 or 5. If it is 5, then $5\mid b$ and $q^{b/5}\equiv1\bmod p$. This is precisely the excluded linear-factor case $D=5,d=1$. Thus $d_p=b$. The other orientation gives $d_q=a$.

In particular $2b\mid p-1$ and $2a\mid q-1$ by oddness. The exact orders also give
$$
\nu_p(\Phi_b(q))=\nu_p(q^{p-1}-1)=v,\qquad
\nu_q(\Phi_a(p))=\nu_q(p^{q-1}-1)=w.
$$
Indeed $p$ divides no $q^e-1$ for a proper divisor $e$ of $b$. Also $(p-1)/b$ is prime to $p$, so the geometric sum in passing from $q^b$ to $q^{p-1}$ is a unit at $p$. Exchange the primes for the other identity.

If $5\mid b$, the order of $q^{b/5}$ is now exactly 5. The last two rows of the table leave the open interval stated above. The proof of the exact orders and of the numerical bound uses only the linear-factor row for fifth powers.

## 4. Raising the numerical bound

Order the positions so $a>b$. We split the interval above the earlier strict bound into two parts.

| Range | Least possible degree attaining $\Lambda$ | Threshold $N$ | Intervals for $P\ge2^N$ | Upper bound on sums |
| --- | ---: | ---: | ---: | ---: |
| $192/25<\Lambda\le169/22$ | 169 | 4056 | 77 | 0.959 |
| $169/22<\Lambda\le269/35$ | 269 | 6456 | 76 | 0.965 |

The successive fractions $192/25,169/22,146/19,269/35$ have cross-determinant 1 for each adjacent pair. If $r/s<c/k<u/e$ and $us-re=1$, then $c=u(sc-rk)+r(uk-ec)\ge u+r$. This argument allows unreduced fractions $c/k$. The intermediate value $146/19$ would require an even degree. These facts give the lower limits in the table for the degree $c$ attaining the maximum.

### Above the thresholds

The [first list](reuse_169_4056.json) and [second list](reuse_269_6456.json) specify an exact cover of $[0.29,0.9]$ in each range. The rows use earlier polynomials and 26 additional polynomials in the odd_poly files. Each row supplies the two interval endpoints scaled by $10^5$, two triples of local threshold, filename and zero-based polynomial index, and three auxiliary primes.

Use [CYCLOTOMIC_BOUND.md, §4](CYCLOTOMIC_BOUND.md) with upper endpoint $u/e$ as in the table. The [large-size checker](check_strict_bound.py) verifies both local orders directly from every polynomial. For $F(Z,H)=\sum c_{ij} Z^iH^j$ with $H$-degree $J$, every term $T^k S^l$ of either expansion
$$
(1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right)
$$
satisfies $ek+ul\ge n$ for the supplied $n$. The plus chart uses $(T,S)=(X_j/d_0,R)$ and the minus chart uses $(-X_i/d_0,U)$. Both denominators are units at the relevant prime. Hence a nonzero value has size at least $(RU)^{n/u}$. The checker uses $W=2n/u$, $C=51W/50$ and verifies at both endpoints
$$
\delta_{ij}=it+j(1-t)-W<0,\qquad
\sum |c_{ij}|\,2^{N\delta_{ij}+C}<1.
$$
This again forces simultaneous vanishing. The [three-prime check](check_half.py) excludes a common zero where $4RU$ is a unit, allowing the origin only when both constants vanish exactly and the linear coefficient matrix is invertible. In that case divide both equations by $\ell^{\min(\nu_\ell(z),\nu_\ell(h))}$ before reduction to get an impossible nonzero vector in the kernel. At least one of the three primes is outside $\{p,q\}$.

### Below the thresholds

The [finite checker](full_order_tail.cpp) enumerates the degrees using $5^a<2^N$. It marks each odd $c$ for which $c/k$ lies in the relevant range for some $1\le k<c$, then takes odd coprime $a>b\ge7$ prime to 3 with at least one marked degree. For each prime $p\ge5$ satisfying $p^a<2^N$ we require $2b\mid p-1$ by §3. The prime sieve is bounded by doubling until the smallest marked exponent reaches the size limit at that base.

For each remaining triple $(p,a,b)$ let $L$ be the bit length of $R=p^a$. Since $t>0.29$ and $P\le2^{51/50}R<2^{L+2}$,
$$
|U-R|<2^{\lceil71(L+2)/100\rceil}=M.
$$
With $s=\lfloor R^{1/b}\rfloor$, the checker verifies by integer exponentiation
$$
s^b<R-M,\qquad (s+1)^b>R+M.
$$
This excludes **all** positive integer second bases in the interval. The [finite log](full_order_tail.log) gives the following counts.

| Upper endpoint | Largest degree searched | First powers | Root intervals | Survivors |
| --- | ---: | ---: | ---: | ---: |
| $169/22$ | 1746 | 4,933,193 | 1,223,312 | 0 |
| $269/35$ | 2780 | 8,025,786 | 1,555,863 | 0 |

Together these computations give the proposed strict bound.

## 5. Reproduction

Run at repository root with Python 3, python-flint 0.9.0, GNU C++17 and GMP. Keep assertions enabled. The odd-root portion alone runs with the standard library using the first command.

~~~sh
python3 check_odd.py
python3 check_full_orders.py > /tmp/full_orders.out
diff -u check_full_orders.log /tmp/full_orders.out
g++ -std=c++17 -O3 -Wall -Wextra full_order_tail.cpp -lgmpxx -lgmp -o /tmp/full_order_tail
/tmp/full_order_tail > /tmp/full_order_tail.out
diff -u full_order_tail.log /tmp/full_order_tail.out
~~~

These commands verify the new certificates and finite ranges. Earlier results have separate reproduction instructions. No existence in the remaining region or general solution of #850 is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument, generated the certificates and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
