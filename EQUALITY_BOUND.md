# Four possible degree pairs at equality in the 23/3 bound

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers. Write $X_i=x+i$ and $Y_i=y+i$, and assume that $X_i,Y_i$ have the same prime support for $i=0,1,2$. Suppose two ratios at distinct positions are
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
for primes $p,q$ and positive integers $a,b$. Write $v=\nu_p(X_j)$, $w=\nu_q(X_i)$, $\Lambda=\max(a/v,b/w)$, $M=\min(a/v,b/w)$ and $P=R+U-2$. Denote the lower and upper entries at the third position by $A,B$.

**Proposed result.** Assuming the earlier arguments through [ORDER_BOUND.md](ORDER_BOUND.md), we have $\Lambda\ge23/3$. In the equality case, label the positions by decreasing degree. The only possibilities left by the following tests are

| $a$ | $b$ | $v$ | $w$ | $M$ | Range of $\log_2 P$ |
| ---: | ---: | ---: | ---: | ---: | --- |
| 23 | 15 | 3 | 2 | $15/2$ | $[782,1332)$ |
| 23 | 22 | 3 | 3 | $22/3$ | $[782,1044)$ |
| 30 | 23 | 4 | 3 | $15/2$ | $[1080,1332)$ |
| 38 | 23 | 5 | 3 | $38/5$ | $[1368,1891)$ |

In particular the degree and valuation attaining the maximum must be $(23,3)$. This rules out $(46,6)$ entirely at equality. The prime opposite degree 23 is $1\bmod46$. At the third position one must also have
$$
 \boxed{E_{8,40}:=\frac{A}{\gcd(A,B^8)}\frac{B}{\gcd(B,A^{40})}>P^{1/10}.}
$$
This strengthens the exponent $1/20$ at equality. No row in the table has been shown to occur. We do not prove $\Lambda>23/3$ in full or address matches without two prime-power ratios here.

## 1. Inputs and choice of orientation

Assume $\Lambda=23/3$. The [earlier list](order_equality.log) has 68 quadruples on 54 degree pairs, $a>b$, $23\le a\le52$, $2^{29a}\le P<2^{1891}$. In particular $P\ge2^{667}$. We use the following facts from [ORDER_BOUND.md, §§1–5](ORDER_BOUND.md). The primes are distinct and at least 5. The degrees are coprime. Exactly one ratio attains the maximum, with degree and valuation $(23,3)$ or $(46,6)$. The opposite prime is $1\bmod46$.

For the polynomial argument in §2 only, interchange the positions if necessary so that $a/v=23/3$ and $b/w=M$. Put
$$
 d=j-i,\qquad z=2X_j/d-1,\qquad h=U-R,\qquad t=\log_P|z|.
$$
Then $zh=P$, $0.29<t\le0.9$, and $2^{-51/50}P\le R,U\le P$. Interchanging the positions negates both $z$ and $h$, preserving $t$. In particular the interval tests are independent of whether the larger degree attains the maximum.

## 2. Two different local orders

For a cap $M\le u/e$ and a polynomial $F\in\mathbb Z[Z,H]$ of $H$-degree $J$, use the two charts
$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right).
$$
For each nonzero coefficient at $T^iS^j$ require $3i+23j\ge n$ in the plus chart and $ei+uj\ge m$ in the minus chart. In this display the indices are monomial exponents. At $(T,S)=(X_j/d,R)$ in the plus chart, $1-T$ is a unit at $p$ and each term has valuation at least $an/23$. At $(-X_i/d,U)$ in the minus chart, $1-T$ is a unit at $q$ and each term has valuation at least $bm/u$ since $w/b\ge e/u$. Both charts evaluate to the same $F(z,h)$ after removing their unit factors. Thus a nonzero integer value satisfies
$$
 |F(z,h)|\ge R^{n/23} U^{m/u}\ge 2^{-C}P^W,\qquad
 W=n/23+m/u,\qquad C=(51/50)W.
$$

At both endpoints of a certified interval the [checker](check_equality.py) verifies, for each of two polynomials $F=\sum c_{ij} Z^iH^j$,
$$
 \Delta_{ij}=ti+(1-t)j-W<0\quad(c_{ij}\ne0),\qquad
 \sum_{i,j}|c_{ij}|\,2^{N\Delta_{ij}+C}<1.
$$
Linearity and convexity extend these tests through the interval. If $P\ge2^N$, each polynomial must vanish. For each pair [the modular check](check_half.py) uses three distinct odd primes. At least one is outside $\{p,q\}$, so $(2+(z-1)h)(2+(z+1)h)=4RU$ is a unit there. All common zeros with this property are excluded, except possibly the origin when both constant terms vanish over the integers and the linear coefficient matrix is invertible modulo that prime. In that case divide both equations by the greatest common power of the auxiliary prime in $z,h$ and reduce. Invertibility forces both reduced coordinates to vanish, a contradiction.

The [exact checks](check_equality.log) cover $[0.29,0.9]$ separately for each row.

| Cap $u/e$ | $N$ | Intervals | Polynomials | Upper bound on sums |
| --- | ---: | ---: | ---: | ---: |
| $7$ | 667 | 34 | 68 | 0.984 |
| $22/3$ | 1044 | 60 | 120 | 0.979 |
| $15/2$ | 1332 | 84 | 168 | 0.980 |

The first row removes 49 quadruples, leaving 19 with distinct degree pairs. For those 19, we improve the lower bounds on $P$ before applying the last two rows.

## 3. Extending the finite sieves

Return to $a>b$. Put $s=\lfloor\log_2 p\rfloor$. The previous finite sieve excludes $s<29$ for these pairs, including the bins that might meet $P\ge2^{29a}$ with $p<2^{29}$. More explicitly, its starting bin was $\lfloor642/a\rfloor$ and $R>2^{642}$. If the new sieve excludes $29\le s<S$, then $P\ge R\ge 2^{aS}$.

* For twelve pairs the smaller degree $b$ equals 23 or 46. Then $p\equiv1\bmod46$. The [progression sieve](eq_progression.cpp) uses the indexing and marking rule proved in [ORDER_BOUND.md, §5](ORDER_BOUND.md) with $S=36$.
* For seven pairs the larger degree $a$ equals 23 or 46. In this case the progression restriction is on $q$. The [second sieve](eq_other.cpp) enumerates all odd primes $p$ in the bins up to $S=34$ for $a=23$ and $S=32$ for $a=46$, with $S$ excluded in each case.

Both programs reuse [the integer Taylor and exact checks](order_sieve.cpp) with the error proof of [ORDER_BOUND.md, §4](ORDER_BOUND.md). Here $a/b<4$ and $29\le s<36$, within the same bounds. The first filter requires $G=\gcd(b,p-1)>2$ and $(b/G)\gcd(G,2)\le6$. For an actual solution $q$ is within $2^{-92}$ of $p^{a/b}$. The Taylor check discards a candidate only if the leading 16 fractional bits exclude that proximity. The exact test tries both the floor and successor, permits odd composite second bases, applies the reverse order filter, and requires
$$
 q\mid R-1,\qquad g=|q^b-R|\ge2,\qquad
 gp\mid2(q^b-1),\qquad gq\mid2(R-1).
$$
These are necessary for either distance between the selected positions. In particular it would be incorrect to impose $p\equiv1\bmod46$ in both searches.

| Log | Filtered combinations of a prime and a degree pair | Exact checks | Survivors |
| --- | ---: | ---: | ---: |
| [Progression](eq_progression.log) | 1,552,504,404 | 47,343 | 0 |
| [Other pairs](eq_other.log) | 701,174,410 | 21,533 | 0 |

Rerunning both sieves reproduced all rows. As a separate diagnostic, [4,815 sampled points](eq_sample.log) were compared with exact roots at 64 fractional bits. Exhaustiveness uses the integer error bounds and full enumeration.

The [enumeration](equality_cases.py) checks the initial list against the degree and valuation inequalities, matches each of the 19 pairs to the sieve logs, and applies the two remaining caps from §2. The test at 1044 removes nine cases. The test at 1332 removes six more, including $(37,23)$ at the exact threshold $36\cdot37=1332$. For the four remaining cases the upper bounds come from every applicable cap and the earlier $P<2^{1891}$. This gives the [table of necessary conditions](equality_cases.log) in the introduction.

## 4. Third-position multiplicities

Every remaining case has $P\ge2^{782}$. Use the orientation of [WINDOW.md, §6](WINDOW.md) for the third chart, with the same weight $23/3$ in both selected charts. Put $K=\gcd(A,B^8)$ and $V=\gcd(B,A^{40})$. In both selected charts require $3i+23j\ge n$. In the cleared third chart require $8i+j\ge r$ and $i+40j\ge s$, and set
$$
 \xi=(40r-s)/319,\qquad\psi=(8s-r)/319,
 \qquad \xi,\psi\ge0.
$$
For valuations $e,f$ of $K,V$ at a common prime, $40e-f,8f-e\ge0$, so
$$
 ie+jf=\frac{40e-f}{319}(8i+j)+\frac{8f-e}{319}(i+40j)\ge\xi e+\psi f.
$$
By [JOINT_CHANGES.md, §2](JOINT_CHANGES.md) the additional factor in the lower bound is at least $2^{-E_2}K^\xi V^\psi$, with $E_2=0$ at the centre and $E_2=\max(J,\xi+\psi)$ at an endpoint. This includes the prime 2.

Suppose $E_{8,40}\le P^{1/10}$. Then $K^\xi V^\psi\ge A^\xi B^\psi P^{-\max(\xi,\psi)/10}$. Using the sizes of $A,B$ in [WINDOW.md, §6](WINDOW.md), the tests in §2 apply with $N=782$ and
$$
 W=2n/23+t\xi+(1+t)\psi-\max(\xi,\psi)/10,
$$
$$
 C=(51/50)(2n/23)+(21/10)\psi+E_2+\mathbf1_{\rm endpoint}(51/50)\xi .
$$
The [checker](check_eq_joint.py) uses the [three-prime separation test with initial forms](check_faces.py) of [HALF_BOUND.md, §§4–5](HALF_BOUND.md). This uses support equivalence at the third position and tests all possible positive ratios of the two valuations at a singular residue. The [verification log](check_eq_joint.log) gives 17 intervals at the centre and 19 at an endpoint, with upper bounds 0.974 and 0.980 respectively. This contradicts the assumed product bound in either placement.

Consequently at least one of $A/K$ and $B/V$ exceeds $P^{1/20}$. The result does not force both changes. This step gives an additional condition on each remaining case. The four-pair count itself follows from §§1–3.

## 5. Reproduction

Use Python 3 with python-flint 0.9.0, assertions enabled, and 64-bit GNU C++17 with GMP. First reproduce [ORDER_BOUND.md, §7](ORDER_BOUND.md) and its inputs. Then run from the repository root

~~~sh
set -eu
python3 equality_cases.py --input > /tmp/eq_other.in
g++ -std=c++17 -O3 -Wall -Wextra eq_progression.cpp -lgmpxx -lgmp -o /tmp/eq_progression
g++ -std=c++17 -O3 -Wall -Wextra eq_other.cpp -lgmpxx -lgmp -o /tmp/eq_other
/tmp/eq_progression > /tmp/eq_progression.log
diff -u eq_progression.log /tmp/eq_progression.log
/tmp/eq_other < /tmp/eq_other.in > /tmp/eq_other.log
diff -u eq_other.log /tmp/eq_other.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit_order.cpp -lgmpxx -lgmp -o /tmp/eq_sample
python3 equality_cases.py --audit > /tmp/eq_sample.in
/tmp/eq_sample < /tmp/eq_sample.in > /tmp/eq_sample.log
diff -u eq_sample.log /tmp/eq_sample.log
python3 check_equality.py > /tmp/check_equality.log
diff -u check_equality.log /tmp/check_equality.log
python3 equality_cases.py > /tmp/equality_cases.log
diff -u equality_cases.log /tmp/equality_cases.log
python3 check_eq_joint.py > /tmp/check_eq_joint.log
diff -u check_eq_joint.log /tmp/check_eq_joint.log
~~~

The three families of certificates for §2 have 6, 31 and 64 JSON files, respectively, indexed from zero. The parameters are $[23,3,u,e,N,0]$. Each row gives two endpoints in units of $10^{-5}$, two records $[n,m,\mathrm{index}]$ and three auxiliary primes. For §4 the three files have parameters $[8,40,782,10,z_0]$, with 10 in hundredths and $z_0=0$ at the centre or 3 at an endpoint. Their records are $[n,r,s,\mathrm{index}]$. Polynomial indices are local to each file and terms are $[i,j,c_{ij}]$. Integer kernels and lattice reduction were used to search for the coefficients. Verification is independent of that search. All power estimates round upwards, including the lower clamp on very negative exponents in §2.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo's direction. Independent mathematical review is pending. The reduction concerns equality only. The strict bound and the general problem remain open in this work.
