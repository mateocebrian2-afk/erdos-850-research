# Large multiplicative orders and a lower bound of 23/3 for two prime-power ratios

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers, $X_i=x+i$ and $Y_i=y+i$. Assume $X_i,Y_i$ have matching sets of prime divisors for $0\le i\le2$. At two distinct positions suppose
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
for primes $p,q$ and positive exponents $a,b$. Write $v=\nu_p(X_j)$, $w=\nu_q(X_i)$, $\Lambda=\max(a/v,b/w)$, $D=\max(a,b)$, $P=R+U-2$. Let $A,B$ denote the lower and upper entries at the remaining position.

**Proposed result.** Assuming the earlier arguments through [WINDOW.md](WINDOW.md), we obtain
$$
 \boxed{\Lambda\ge23/3.}
$$
In particular $\Lambda>61/8$ and $\Lambda>84/11$. The possible equality $\Lambda=23/3$ reduces to **54 degree pairs** with $D\le52$ and $2^{29D}\le P<2^{1891}$. In the ratio attaining the maximum, the degree and the corresponding lower valuation must be $(23,3)$ or $(46,6)$. The opposite prime is $1\bmod 46$.

Two additional necessary conditions apply throughout $\Lambda\le31/4$.

* For $d_p=\operatorname{ord}_p(q)$ and $d_q=\operatorname{ord}_q(p)$,
$$
 \boxed{\frac{b}{d_p}\gcd(d_p,2)\le6,\qquad
        \frac{a}{d_q}\gcd(d_q,2)\le6.}
$$
* At the third position,
$$
 \boxed{\frac{A}{\gcd(A,B^8)}\frac{B}{\gcd(B,A^{40})}>P^{1/20}.}
$$

The first condition strengthens the earlier order test and enters the finite sieve. The second imposes further restrictions on the remaining cases. We do not assume any upper bound on third-position multiplicity changes to prove the numerical lower bound on $\Lambda$. This is a partial result on #850. The argument does not show that every match has two prime-power ratios.

## 1. Starting information

We can assume $\Lambda\le31/4$. From [WINDOW.md, §§1–5](WINDOW.md) we have distinct primes $p,q\ge5$, coprime degrees, $v,w\ge1$, $\min(a/v,b/w)>6$, $\Lambda>38/5$, $P\ge2^{644}$ and $d_p,d_q>2$. With $d=j-i$, $z=2X_j/d-1$, $h=U-R$ and $t=\log_P|z|$,
$$
 zh=P,\quad hX_i=d(R-1),\quad hX_j=d(U-1),\qquad
 0.29<t\le0.9,\quad |h|\ge2.
$$
Also $2^{-51/50}P\le R,U\le P$, $R/3<U<3R$, $p^v\mid q^b-1$ and $q^w\mid p^a-1$. In particular $d_p\mid b$ and $d_q\mid a$.

## 2. Passing to the first power congruent to either sign

Let $s=d_p/\gcd(d_p,2)$, $k=b/s$ and $Y=q^s$. Then $Y^k=U$, and $Y\equiv\sigma\bmod p$ for a sign $\sigma$ with $\sigma^k=1$. Indeed for odd order we get $+1$, and for even order the half power gives $-1$ and $k$ is even.

Suppose $k\ge7$. Put $X=\log_2 R>642$. Since $k\le b\le\log_2 P<X+2$, we have $2k\le R^{1/61}$ by checking $2(X+2)\le2^{X/61}$ at 642 and comparing logarithmic derivatives. For $c=\nu_p(k)$ we get $p^c\le k<p^v$. Lifting the difference of $k$th powers at the odd prime $p$ gives
$$
 \nu_p(Y^k-\sigma^k)=\nu_p(Y-\sigma)+c .
$$
This follows by the divided difference for the prime-to-$p$ part and the binomial expansion for each factor of $p$. Hence $Y-\sigma=Kp^{v-c}$ with an integer $K\ge1$.

The point is that the approximation in [WINDOW.md, §5](WINDOW.md) works for the composite base $Y$ as well. In detail,
$$
 \begin{aligned}
 |K^k-p^{a-k(v-c)}|
 &\le\frac{k(Y+1)^{k-1}+|h|}{p^{k(v-c)}}\\
 &\le 3k(1+1/Y)^{k-1}k^k R^{1-4k/31-1/k}
       +4k^k R^{0.71-4k/31}.
 \end{aligned}
$$
Here $Y^k<3R$, $|h|<P^{0.71}$ and $p^v\ge R^{4/31}$. For $k\ge8$ the first term is at most $R^{1-4k/31-1/k+(k+1)/61}$, since $3k\,2^{k-1}k^k\le(2k)^{k+1}$. The exponent is below $-0.009$ at 8 and decreases thereafter. For $k=7$ use $Y^7>P/4$ to get $(1+1/Y)^6<2$, so the first term is at most $42\cdot7^7R^{-10/217}<1/4$. For all $k\ge7$ the second is at most $4R^{0.71-k(4/31-1/61)}<1/4$.

Thus the distance is below $1/2$. A negative exponent gives distance at least $1-1/p$. Otherwise equality of integers forces $k\mid a$, since $K^k$ is a power of $p$. But $k\mid b$ and $\gcd(a,b)=1$. This proves $k\le6$. Interchanging the positions proves the other assertion.

**Usable filter.** Put $G=\gcd(b,p-1)$. Since $d_p\mid G$, we have $d_p/\gcd(d_p,2)\mid G/\gcd(G,2)$. Consequently
$$
 G>2,\qquad (b/G)\gcd(G,2)\le6.
$$
Apply the same test to $\gcd(a,q-1)$. In particular every prime power $\ell^j\mid a$ with $\ell\ge7$ divides $q-1$, because $a/d_q$ has no prime divisor above 5. The corresponding statement holds for $b$ and $p-1$.

## 3. The high range of $P$

We show that $\Lambda\le23/3$ forces $P<2^{1891}$. No upper bound on the degrees enters this step.

Use the two local charts and separation argument of [WINDOW.md, §2](WINDOW.md) at the common weight $23/3$. For $F=\sum c_{ij} Z^iH^j$ with $H$-degree $J$, in both substitutions
$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right)
$$
require $3i+23j\ge n$ for every nonzero $T^iS^j$. At $(X_j/d,R)$ in the plus chart, $1-T$ is a unit at $p$ and $iv+ja\ge an/23$. At $(-X_i/d,U)$ in the minus chart the analogous bound is $bn/23$ at $q$. Thus a nonzero value has
$$
 |F(z,h)|\ge(RU)^{n/23}\ge2^{-C}P^W,\qquad
 W=2n/23,\quad C=(51/50)W.
$$
The [exact checker](check_order_bound.py) verifies the two orders and, at both endpoints of each interval, checks
$$
 \Delta_{ij}=ti+(1-t)j-W<0,\qquad
 \sum_{i,j}|c_{ij}|\,2^{1891\Delta_{ij}+C}<1.
$$
Linearity and convexity extend the inequalities between the endpoints. Hence at $P\ge2^{1891}$ the triangle inequality forces the two listed polynomials to vanish simultaneously. The checker uses [three auxiliary primes](check_half.py) for each pair. At least one is outside $\{p,q\}$, so $4RU$ is a unit there. All common residues with this property are excluded, except possibly the origin when the constants vanish exactly and the linear parts are invertible. In that case divide by the smaller common prime power in $z,h$ before reducing to contradict invertibility.

The [verification log](check_order_bound.log) gives 70 intervals covering $[0.29,0.9]$, 140 polynomial entries and an upper bound of 0.967 on the sums. The search used integer kernels and scaled lattice reduction. Verification uses the supplied integer coefficients and rational upper bounds independently of the search.

## 4. The finite computations

Order the positions by $a>b$, which is possible by coprimality since $a,b\ge7$. Assume $38/5<\Lambda\le23/3$.

**Degrees from 120 onwards.** For $P<2^{1891}$ we have $a<1891$ and $p<2^{1891/120}<2^{16}$. The [tail search](order_tail.py) uses the six-unit window of [HALF_BOUND.md, §1](HALF_BOUND.md). In fact $|h|q\le2(R-1)$ and $R<3U$ imply
$$
 |q-R^{1/b}|\le |h|/R^{1-1/b}<2R^{1/b}/q<6.
$$
The program permits composite odd second bases and tests the two possible distances separately. It finds [zero survivors](order_tail.log) in 15,004,048 root intervals from 97,079 first powers.

**Degrees below 120.** The [enumeration](order_cases.py) uses $6v<a$, $6w<b$, so $1\le v,w\le19$ suffice. It imposes the normalized bounds and coprimality. There are 1,546 quadruples giving 627 distinct pairs. A pair may occur with different maxima.

| Maximum | Quadruples | Distinct pairs for this maximum |
| --- | ---: | ---: |
| $99/13$ | 155 | 64 |
| $61/8$ | 241 | 102 |
| $84/11$ | 71 | 29 |
| $107/14$ | 242 | 102 |
| $23/3$ | 837 | 347 |

Every quadruple with $a<61$ has $\Lambda=23/3$. Indeed the first fraction strictly between $38/5$ and $23/3$ in order of increasing denominator is $61/8$, as one sees by checking denominators through 8. For $a\ge61$ set $N=1891$. For $a<61$ set $N=29a$.

The [sieve](order_sieve.cpp) excludes $P<2^N$ for each pair. Since $R>2^{642}$, it suffices to check primes in bins $[2^s,2^{s+1})$ with $\lfloor642/a\rfloor\le s<\lceil N/a\rceil$. It first applies the test in §2 to $p$. As $t>0.29$ and $b\ge7$,
$$
 |q-p^{a/b}|\le |h|/R^{1-1/b}<4P^{1/7-0.29}<2^{-92}.
$$
For each exact root check it tests the floor and its successor. It allows odd composite second bases, applies the analogous necessary test to $q$ and requires $q\mid R-1$, $g=|q^b-R|\ge2$, $gp\mid2(q^b-1)$ and $gq\mid2(R-1)$. These divisibilities follow from the two position equations for either distance.

Here are the changes in the integer Taylor filter of [WINDOW.md, §4](WINDOW.md). Below bin 16 it uses direct integer roots. Otherwise $\gamma=a/b\le119/7=17$. With
$$
 k=\min(16,\lfloor(s+1)/2\rfloor),\qquad x_0=2^k\lfloor p/2^k\rfloor,\qquad d_0=p-x_0,
$$
take $Q=\lceil(s+1)\gamma\rceil$, $J=\lceil(Q+40)/(s-k)\rceil$ and $L=64\lceil(k(J-1)+32)/64\rceil$. The absolute binomial coefficients are at most $2^{17}$ by comparison with the integer case through 17 and the decreasing ratio thereafter. Since $d_0/x_0<2^{k-s}$, the omitted tail from degree $J$ is at most $2^{Q+18-J(s-k)}\le2^{-22}$. The scaled coefficients start at $\lfloor(2^{Lb}x_0^a)^{1/b}\rfloor$ and use the multiplier $(a-(j-1)b)/(jbx_0)$ with truncation towards zero. Its absolute value is at most $17/2^{16}<1/2$. Thus the scaled coefficient errors are below 2. Since $J<128$, total rounding error is below $2J\,2^{k(J-1)-L}\le2^{-24}$. Even with the near-integer allowance this gives less than $2^{-16}$. The leading 16 fractional bits of the fixed-point Horner evaluation modulo $2^L$ must be all zero or all one.

The [row log](order_sieve.log) lists degrees, inclusive and exclusive bin limits, combinations after the first filter, exact checks and survivors. The [totals](order_cases.log) are 802,975,826 combinations, 275,583 exact checks and zero survivors. A [sample audit](audit_order.cpp) compares 55,065 points with exact roots at 64 fractional bits. Exhaustiveness relies on the integer error bounds and enumeration.

Together with §3 the sieve rules out every degree $D\ge61$ when $\Lambda\le23/3$. Since only equality is possible below 61, this proves $\Lambda\ge23/3$.

## 5. Equality and the progression modulo 46

If $\Lambda=23/3$, exactly one of the two degrees is $23m$ with corresponding lower valuation $3m$ for some positive integer $m$. Both attaining the maximum would contradict coprimality. Since $D\le60$, we have $m=1$ or 2. By §2 the opposite prime is $1\bmod23$ and hence $1\bmod46$.

The [initial small list](order_small.log) has 66 pairs and 91 quadruples. For $53\le a\le60$, the larger degree cannot be 23 or 46, so $b=23$ or 46 and $p\equiv1\bmod46$. There are twelve such pairs. The [progression sieve](order_46.cpp) covers the remaining bins $29\le s<\lceil1891/a\rceil$ for these pairs using the same Taylor and exact checks as §4. In a block with even endpoints $[l,h)$ the program represents candidates by $46k+1$ for $\lceil l/46\rceil\le k<\lceil h/46\rceil$. For each odd prime $r\ne23$ with $r^2<h$, take $u$ inverse to $r$ modulo 46. Then
$$
 46k+1\equiv0\bmod r \quad\Longleftrightarrow\quad
 k\equiv(ur-1)/46\bmod r .
$$
The sieve removes these candidates from $r^2$ onwards. The [log](order_46.log) records 678,108,595 filtered combinations and 20,746 exact checks with no survivors. Changing the block length from $2^{20}$ to $2^{21}$ reproduced the same rows.

The [equality checker](order_equality.py) matches the twelve additional rows to the previous enumeration. The [residual list](order_equality.log) contains **54 pairs and 68 quadruples** with $23\le D\le52$. In each case $2^{29D}\le P<2^{1891}$. These are necessary numerical possibilities. Existence for any of the listed cases remains undecided. The list applies only at equality.

## 6. A third-position constraint through 31/4

Return to $\Lambda\le31/4$, so the bound $P\ge2^{644}$ and $0.29<t\le0.9$ still apply. In the third chart of [WINDOW.md, §6](WINDOW.md) take $K=\gcd(A,B^8)$ and $V=\gcd(B,A^{40})$. For every term in the cleared third chart impose $8i+j\ge r$ and $i+40j\ge s$, and put
$$
 \xi=(40r-s)/319,\qquad \psi=(8s-r)/319,
$$
both nonnegative. At any common prime the valuations $e,f$ of $K,V$ satisfy $e\le8f$ and $f\le40e$, so
$$
 ie+jf=\frac{40e-f}{319}(8i+j)+\frac{8f-e}{319}(i+40j)\ge\xi e+\psi f.
$$
This counts a common prime once. The additional factor in the nonzero lower bound is at least $2^{-E_2}K^\xi V^\psi$ by [JOINT_CHANGES.md, §2](JOINT_CHANGES.md), including the check at 2. Here $E_2=0$ at the centre and $E_2=\max(J,\xi+\psi)$ at an endpoint.

Suppose $(A/K)(B/V)\le P^{1/20}$. Then $K^\xi V^\psi\ge A^\xi B^\psi P^{-\max(\xi,\psi)/20}$. Use order at least $n$ at weight $31/4$ in each of the two selected charts. The size bounds in [WINDOW.md, §6](WINDOW.md) give the tests of §3 with 644 in place of 1891 and
$$
 W=8n/31+t\xi+(1+t)\psi-\max(\xi,\psi)/20,
$$
$$
 C=(51/50)(8n/31)+(21/10)\psi+E_2+\mathbf1_{\rm endpoint}(51/50)\xi.
$$
The [checker](check_order_joint.py) uses the [three-prime test with initial forms](check_faces.py) of [HALF_BOUND.md, §§4–5](HALF_BOUND.md). This incorporates support equivalence at the third position and checks every possible positive ratio of the two valuations at a singular residue. The [log](check_order_joint.log) gives 16 intervals at the centre and 23 at an endpoint. Upper bounds on the sums are 0.988 and 0.989 respectively. This contradicts the assumed product bound in either placement.

Thus some prime must have $\nu_\ell(A)>8\nu_\ell(B)$ or $\nu_\ell(B)>40\nu_\ell(A)$. The proof does not force both changes. This estimate complements the earlier product bounds at factors 4 and 20, and 6 and 30, which retain their larger exponents.

## 7. Reproduction

Use Python 3 with python-flint 0.9.0, assertions enabled, and 64-bit GNU C++17 with GMP. Reproduce the input results in [WINDOW.md](WINDOW.md) and its references. From the repository root run

~~~sh
python3 order_cases.py > /tmp/order_cases.log && diff -u order_cases.log /tmp/order_cases.log
python3 order_cases.py --small > /tmp/order_small.log && diff -u order_small.log /tmp/order_small.log
python3 order_cases.py --input > /tmp/order_input.txt
g++ -std=c++17 -O3 -Wall -Wextra order_sieve.cpp -lgmpxx -lgmp -o /tmp/order_sieve
/tmp/order_sieve < /tmp/order_input.txt > /tmp/order_sieve.log && diff -u order_sieve.log /tmp/order_sieve.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit_order.cpp -lgmpxx -lgmp -o /tmp/audit_order
/tmp/audit_order < /tmp/order_input.txt > /tmp/audit_order.log && diff -u audit_order.log /tmp/audit_order.log
python3 order_tail.py > /tmp/order_tail.log && diff -u order_tail.log /tmp/order_tail.log
g++ -std=c++17 -O3 -Wall -Wextra order_46.cpp -lgmpxx -lgmp -o /tmp/order_46
/tmp/order_46 > /tmp/order_46.log && diff -u order_46.log /tmp/order_46.log
python3 order_equality.py > /tmp/order_equality.log && diff -u order_equality.log /tmp/order_equality.log
python3 check_order_bound.py > /tmp/check_order_bound.log && diff -u check_order_bound.log /tmp/check_order_bound.log
python3 check_order_joint.py > /tmp/check_order_joint.log && diff -u check_order_joint.log /tmp/check_order_joint.log
~~~

The 51 order_bound files numbered 0 through 50 store parameters $[23,3,1891]$. Rows give endpoints in units of $10^{-5}$, two records $[n,\mathrm{index}]$ and three primes. Each polynomial lists $[i,j,c_{ij}]$ with zero-based indices local to each file. The three order_joint files store $[8,40,644,5,z_0]$, with 5 in hundredths and $z_0=0$ at the centre or 3 at an endpoint. Their records give $[n,r,s,\mathrm{index}]$. All power estimates round upwards. The lower clamp on very negative exponents in §3 only increases the sums.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo's direction. Independent mathematical review is pending. The strict inequality above $23/3$, the entire range through $31/4$ without further assumptions, and the general problem remain open in this work.
