# Arbitrary prime multiplicities in the two-prime loss case

Mateo Cebrián Fraile · 24 December 2026 · Proposed partial results for independent review

Let $x<y$ be positive integers with equal prime supports at corresponding offsets $0,1,2$. Assume $x\mid y$, $x+2\mid y+2$, $x+1\nmid y+1$, and $K=(y-x)/\operatorname{lcm}(x,x+2)$ odd with exactly two distinct prime factors. The repeated primes studied here are in the **exponent parameter** $W$.

* For any admissible witness prime $p$, its multiplicity in $W$ can be arbitrary in the lifting formulas. Even if $p$ divides a power exponent, there are exactly $\gcd(h,p-1)$ separate branches for either base, with no branching at subsequent digits.
* With $f$ admissible primes, a fixed exponent tuple leaves at most $2f$ candidate pairs in a band $Y\le m<Y^2$, $Y\ge3^M$, after the prime-power and center checks. This works without knowing the assignment of primes to the endpoints.
* For $P$ the product of the distinct primes in the two excess quotients, $\log(W/P)<5386$. If $P$ has only two prime factors then $\log(W/P)<71$ and $\nu_5(W)\le44$.
* Two lifts exclude $W=650=2\cdot5^2\cdot13$. Together with [PR 31](SHORT_RUNGE.md) this gives $W\ge680$.

The local theorem extends the base recovery in [PR 27](LOSS_LIFT.md), which already allowed arbitrary valuations in its normalized polynomial. The local conditions remain compatible by [PR 28, Section 2](PAIRED_ROOTS.md). Excluding all pairs still requires a global argument or further certified computation.

## 1. Inputs

Use the analytic reductions of [PR 25](TWO_ODD_POWERS.md), [PR 26](LOSS_ORDERS.md) and [PR 27, Sections 1–2](LOSS_LIFT.md). For powers $A\ge7,B\ge3$ of distinct odd primes and **reduced** positive exponents we have
$$
 K=A^aB^b,\quad Q=B^R,\quad Z=A^T,\quad m=x+1=KQ,\quad
 n=y+1=KZ,\quad 2Z=m^2+2Q-1.
$$
Here $T>6a$, $\gcd(a,T)=\gcd(b,R)=1$ and $\nu_2(T)=\nu_2(R)\ge1$. Write
$$
 h=\gcd(T,R),\quad i=T/h,\quad j=R/h,\quad
 v=b+R,\quad M=\max(T/2,v),\quad \beta=bi,\quad W=hij+aj+3bi.
$$
Thus $W$ is even and $T,v\le W<3Tv/h\le3M^2$. For $\epsilon=\pm1$ set
$$
 C_\epsilon=\frac{n-\epsilon}{m-\epsilon},\qquad D_\epsilon=\gcd(C_\epsilon,m-\epsilon).
$$
For an odd prime $p$ write $s=\nu_p(W)$, $g=\nu_p(\beta)$, $c=\nu_p(h)$ and $d=s-g$. Call $p$ admissible if
$$
 p\mid W,\quad p\nmid ij,\qquad 2^{1+\nu_2(h)}\mid p-1,\qquad d>c.
$$
In particular $p\ge5$ and $\nu_p(T)=\nu_p(R)=c$. If $c>0$ then $g=0$ by coprimality.

For $p\mid C_\epsilon$ put $k_p=\nu_p(C_\epsilon)-\nu_p(m-\epsilon)-s$. Neither quotient shares a prime with the other one. When $k_p>0$, PR 27 shows that $p$ is admissible and $\nu_p(m-\epsilon)=d$. On both sides together
$$
 \prod_{k_p>0} p^{k_p}>\frac{m^2}{9W},
 \qquad \text{and on each side}\quad
 \prod_{p\mid C_\epsilon,\ k_p>0}p^{k_p}>\frac m{3W}. \tag{1}
$$
The second bound is from [PR 28, Section 1](PAIRED_ROOTS.md).

## 2. A lift that keeps track of all lost digits

Suppose $k_p\ge k\ge1$. Write $z=-\epsilon K-1=p^d u$. By PR 27 the unit $u$ solves
$$
 H(u)=\frac{(1+p^du)^{W-\beta}-(1-p^du)^\beta}{p^{s+d}}
 \equiv0\pmod{p^k}.
$$
The coefficients of $H$ are integral and modulo $p$ it is
$$
 (W/p^s)u+(\beta/p^g)u^2 .
$$
Indeed, after multiplication by the unit series $(1+p^du)^\beta$ the numerator is $(1+p^du)^W-(1-p^{2d}u^2)^\beta$. The first two terms survive since $s+d=g+2d$. Higher terms vanish after reduction by $\nu_p\binom{N}{j}\ge\nu_p(N)-\nu_p(j)$ for $1\le j\le N$. Thus the unit root starts at $-(W/p^s)/(\beta/p^g)$ and has derivative $-W/p^s$ modulo $p$. This fixes $z$ modulo $p^{k+d}$.

For either base $U$ use the corresponding exponent $E$ and equation
$$
 \begin{array}{c|c|l}
 U&E&G(U)\\ \hline
 A&T&(1+z)U^T+1\\
 B&R&(1+z)^2U^R+1-z
 \end{array}
 \qquad G(U)\equiv0\bmod p^{k+d}. \tag{2}
$$
The equations follow from $Z\equiv-1/(1+z)$ and $Q\equiv-(1-z)/(1+z)^2$ modulo $p^{\nu_p(C_\epsilon)}$. By the common-divisor identity of PR 26 we need $U^h\equiv-1\bmod p$. There are exactly $\gcd(h,p-1)$ such residues by cyclicity and admissibility. Each satisfies $U^E\equiv-1\bmod p$ since $E/h$ is odd.

**Base precision.** Each starting residue gives one and only one class of $U$ modulo
$$
 \boxed{p^{k+d-c}}. \tag{3}
$$
To see this, any representative $r$ of the starting residue satisfies $r^{E/p^c}\equiv-1\bmod p$ since the $p$-power map is the identity modulo $p$. Hence $r^E+1$ is zero modulo $p^{c+1}$. As $d>c$, this starts (2) to that precision. Within this residue class, if $G(r)\equiv0\bmod p^{N+c}$ then
$$
 \frac{G(r+p^Nt)}{p^c}
 \equiv\frac{G(r)}{p^c}+p^Nt\,\frac{G'(r)}{p^c}\pmod{p^{2N}},\quad N\ge1.
$$
The derivative after division is a unit. For terms of order $j\ge2$ the valuation after division is at least $jN-\nu_p(j)\ge2N$ since $p\ge5$. Thus each further digit is unique, and a Newton step can double the base precision. Computing $G$ at modulus $p^{N+c}$, rather than only $p^N$, is essential when $p\mid h$. The input $z$ supports precisely this calculation through $N=k+d-c$. This establishes (3) for the separate equations with the stated starting restriction. It does not assert that every combination of two branches satisfies the same sign condition.

Moreover $\nu_p(U^h+1)=d$ for these classes. Indeed $Z+1$ has numerator $z$ and $Q+1$ has numerator $z(3+z)$ up to units. Both have valuation $d$ since $p\ge5$ and $k\ge1$. Passing to $U^h+1$ preserves it because $p\nmid ij$. For any two classes on the same side of table (2), their $h$-th powers agree modulo $p^{k+d}$ since raising to $E/h$ is injective on the class $-1\bmod p$.

The [reference implementation](multiple_roots.py) returns the separate classes and their modulus. It expects a prime as input. The [digit comparison](check_multiple_roots.py) uses the different coordinate $y=-z/(1+z)$ of Section 5. It tests 82 local rows, including $s=9$, $g=8$ or $c=8$, and up to 16 starting residues. All 492 comparisons agree. See the [control output](multiple_roots.log).

## 3. Covering a band without assigning the primes

The following strengthens the product count in PR 27, Section 3, using products of a variable length. Let $f$ count **all** admissible primes, and assume $W\ge260$ by PR 28. PR 27 gives $M\ge7$, $f\le M/3$. In particular $m>3^M>27M^2>9W$ (check $M=7$ and then consecutive ratios). By (1), $f\ge2$.

Let $Y\ge3^M$ and $Y\le m<Y^2$. By (1) at least one admissible $p$ has $p^{k_p}>Y^{1/f}$. For each admissible $p$ let $k$ be the least positive integer with $p^{kf}>Y$. Take $U=A$ when $T/2\ge v$ and $U=B$ otherwise. We have
$$
 U^M<m,\qquad U<Y^{2/M}<p^k.
$$
Thus for the prime that works, the actual $U$ is the least positive representative in (3). Enumerate these representatives at every admissible prime and retain only prime powers below $Y^{2/M}$. The function **band** returns the representatives before testing prime powers. Given $U$, the other base is unique if it exists. For fixed $A$ the right side of the center equation increases strictly in $B$. For fixed $B$ the function $A^{2a}(2A^{T-2a}-B^{2v})$ increases strictly once positive and must equal $2B^R-1$.

**At most two prime powers per prime.** The retained representatives for one $p$ must be powers of distinct primes. Otherwise $q^e,q^{e'}$ with $e'>e$ satisfy $q^{h(e'-e)}\equiv1\bmod p^{k+d}$, whereas $\nu_p(q^{2he}-1)=d$. Raising the first congruence to $2e$ and applying the odd-prime lifting formula yields $p^k\mid e'-e$, impossible since $e'-e<q^{e'}<p^k$.

Put $l=\lfloor M/(2f)\rfloor$. Every product of $l$ retained representatives, with repetition, is below $Y^{2l/M}\le Y^{1/f}<p^k$. All have the same $h$-th power modulo $p^{k+d}$. If two agree modulo $p$, their difference is divisible by $p^{k+d-c}$ by the lifting formula, hence they are equal. Their number is therefore at most $h$ by the polynomial root bound over the residue field.

But $W>48 f^2$. For $f=2$ this follows from $W\ge260$, for $f=3$ from $W\ge2\cdot5\cdot13\cdot17$, and for $f\ge4$ from $W\ge2\cdot5^f$. Since $W<6M^2/h$, we get $M^2/(8f^2)>h$. Three retained powers would give at least
$$
 \binom{l+2}{2}>\frac{M^2}{8f^2}>h
$$
distinct products by unique factorization. This proves the claimed $2f$ bound per band. It does not bound the time needed to calculate or filter the residues.

Starting at $Y=3^M$ and replacing $Y$ by $Y^2$ covers the full range in $O(\log W)$ bands by the height bound $\log m\ll W^4\log W$ of PR 28. This gives $O(f\log W)$ candidate pairs per fixed tuple, uniformly in the multiplicities. The absolute numerical range is still large.

## 4. A global bound for the repeated part of $W$

In this section let $S$ be the primes of $(C_1/D_1)(C_{-1}/D_{-1})$, and $P=\prod_{p\in S}p$. These primes can include ones with $k_p\le0$, so $S$ must be distinguished from the admissible primes. By [PR 30, Sections 1–2](FINITE_LOSS.md), $P\mid W$ and $p\equiv1\bmod 2^{1+\nu_2(h)}$ for every $p\in S$. In particular $W/\operatorname{rad}(W)\le W/P$.

Write $u=\log W$, $t_0=1+|S|$, $L=\log m$. Apply inequality (7) of [PR 30](FINITE_LOSS.md), dividing by $\sqrt P$ before taking logs. As $t_0\le u$, $u<190000$ and $1+\log(3Lt_0)<10u$ by the explicit bound $L\le10^4W^4u$ from that note, we obtain
$$
 \frac12\log(W/P)
 <\log(3\cdot10^7)+4.5\log t_0+\log(10u)
 +\sum_{p\in S}\left(\log(30\log p)-\frac12\log p\right). \tag{4}
$$
Keep only positive contributions and sum over **all** primes in the required progression. The summand is negative and decreasing from $2^{17}$ onwards. The [exact calculation](multiplicity_bound.py) uses the rational logarithm enclosures and sieve from [loss_constant.py](loss_constant.py). It gives the following strict upper bounds, rounded outwards.

| Lower bound on $\nu_2(h)$ | 1 | 2 | 4 | 8 | 12 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Upper bound on $\log(W/P)$ | 5386 | 2743 | 828 | 209 | 175 | 173 |

Full [calculation log](multiplicity_bound.log). In particular, if $\nu_2(h)\ge16$, every prime in $S$ has multiplicity at most 15 in $W$ since $15\log(2^{17})>173$.

If $|S|=2$, PR 30 gives $u<90$. With $t_0=3$ each summand in (4) is at most $\log 60-1$ by maximizing $\log(30x)-x/2$ over $x>0$. Hence $\log(W/P)<71$. Because $W$ is even and $P$ is odd and squarefree, $\nu_5(W)\ge45$ would force $W/P\ge2\cdot5^{44}>e^{71}$. For example, this excludes **every** $W=2^z5^s13^r$ with $z,r\ge1$ and $s\ge45$: both excess quotients exceed 1 and are coprime, so $S$ would have to be exactly $\{5,13\}$. This argument excludes an infinite range of exponent parameters without lifting them individually.

## 5. The first repeated witness at $W=650$

Here (1) forces the two primes 5 and 13 on separate sides since $m>7^4>3W$. Thus $h\equiv2\bmod4$, $\gcd(ij,65)=1$, $13\nmid hb$ and $25\nmid hb$. The last condition is exactly $2>g+c$ at 5. The table shows both enumerations for the forced prime $p=5$.

| $g$ | $c$ | $d$ | Tuples | Precision checks per implementation |
|---:|---:|---:|---:|---:|
| 0 | 0 | 2 | 676 | 6,984 |
| 0 | 1 | 2 | 135 | 1,386 |
| 1 | 0 | 1 | 134 | 1,395 |
| | | Total | 945 | 9,765 |

For any $N\ge1$ with $m>3W5^N$, (1) implies $k_5>N$. Use Section 2 with $k=N$, keeping only $N$ base digits since $N+d-c>N$. For $B$ the two initial roots are $\pm2$. Let $B_N$ represent the lift of 2 in $[0,5^N)$, and $l_N=\min(B_N,5^N-B_N)$. The opposite root stays opposite, so $B\ge l_N$.

The [audit](repeated_audit.py) starts at the strict lower bound $m>\max(7^{T/2},7^a3^v)$. At each precision $N=1,\ldots,32$ it updates this lower bound with $l_N^v$ only if the existing bound is at least $3W5^N$. It computes both congruences by digit trials, checking uniqueness, and reaches $m>3W5^{64}$ in every row.

From 64 onwards use the induction of [PR 31, Section 3](SHORT_RUNGE.md), doubling $N$ and capping the final step at $N_*=16+\lceil H/4\rceil$ where $B^2\le2^H$ by its Section 2. At every such precision both programs check $l_N\ge5^{N-16}$. Therefore
$$
 m>B^v\ge5^{v(N-16)}>3W5^{2N},
$$
using $v\ge3$ and $5^{16}>3W$. At $N_*$ we obtain $B^2\ge5^{2(N_*-16)}>2^H$, impossible.

The [first lift](repeated_lift.cpp) uses $z$ and the derivative of $H$ from Section 2. The [second lift](audit_repeated.cpp) substitutes $y=-z/(1+z)=5^d u'$ and uses
$$
 (1+y)^{W-2\beta}(1+2y)^\beta=1,\qquad B^R=-(1+y)(1+2y).
$$
For the first equation subtract 1 and divide by $5^{s+d}$. Its unit root starts at $(W/5^s)/(\beta/5^g)$. At the old solution precision the derivative in $u'$ equals
$$
 \frac{W/5^s+2((W-\beta)/5^g)u'}{(1+y)(1+2y)}
$$
modulo that precision. In the base step divide the residual by $5^c$ and use reciprocal derivative $-B/((R/5^c)(1+y)(1+2y))$ at the old solution. Both programs update inverse approximations by Newton iteration and check the final polynomial congruences. They use full residues for inequalities and compare final $B_N$ only modulo $1000000007$, together with the precision counts and inputs.

The [generator](repeated_bounds.py) loops over $h,i,j,a$ and solves for $b$. The audit enumerates $T,R,b$ and solves for $a$, recomputing the heights. The largest $H$ is 12,354,174 and the largest precision is 3,088,560. The [compact log](repeated.log) records hashes and counts. No even integer strictly between 650 and 680 has two distinct prime factors congruent to 1 modulo 4. Hence, using PR 31 for $W<650$, we obtain $W\ge680$.

## 6. Reproduction and limits

Use Python 3.9 or later and 64-bit C++17 with GMP. Keep assertions enabled. Both large runs may be sharded by row and restored to the input order.

~~~sh
python3 check_multiple_roots.py | diff -u multiple_roots.log -
python3 multiplicity_bound.py | diff -u multiplicity_bound.log -
python3 repeated_bounds.py > repeat.in
g++ -std=c++17 -O3 -Wall -Wextra repeated_lift.cpp -o lift650 -lgmpxx -lgmp
g++ -std=c++17 -O3 -Wall -Wextra audit_repeated.cpp -o check650 -lgmpxx -lgmp
./lift650 < repeat.in > first.log
./check650 < repeat.in > check.log
python3 repeated_audit.py repeat.in first.log check.log | diff -u repeated.log -
~~~

The C++ programs are for the indicated finite run. The arbitrary-prime Python routines use unbounded integers and enumerate initial residues directly. They provide no practical runtime guarantee for large primes or heights. The finite tests do not certify the analytic proof. A useful next test of the multi-prime argument is $W=2210=2\cdot5\cdot13\cdot17$, where one side could use more than one prime. The control file exercises a single band of one synthetic row at that value and makes no exclusion claim there.
