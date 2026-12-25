# The bound 77/10 and a seventh-power restriction

26 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers, with $X_i=x+i$ and $Y_i=y+i$ having the same set of prime divisors for $0\le i\le2$. At two distinct positions let
$$
R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
for primes $p,q$ and positive integral exponents. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$ and $\Lambda=\max(a/v,b/w)$.

**Proposed results, subject to the earlier reductions.**
$$
\boxed{\Lambda\ge77/10}.
$$
At equality one degree and initial multiplicity must be $(77,10)$. The other pair $(d,k)$ is among the 50 choices in [the log](check_tenths_all.log), with 22 different degrees, all at most 107. The prime opposite 77 is 1 modulo 154. For $\Lambda\le31/4$ and $7\mid ab$, §5 restricts the remaining size parameter. A [separate argument](RATIONAL_TENTHS.md) applies some of the coefficients to rational ratios.

## 1. Inputs and notation

Assume $\Lambda\le31/4$. We use [HUNDRED_BOUND.md](HUNDRED_BOUND.md), [FULL_ORDERS.md](FULL_ORDERS.md) and their dependencies. We have $\Lambda>100/13$, $\min(a/v,b/w)>6$, $\gcd(ab,30)=1$, $\gcd(a,b)=1$ and both degrees are at least 7. The bases are distinct, $\operatorname{ord}_p(q)=b$ and $\operatorname{ord}_q(p)=a$. Hence $2b\mid p-1$, $2a\mid q-1$ and $p,q>13$.

Write $d_0=j-i$, $z=2X_j/d_0-1$, $h=U-R$, $P=R+U-2$ and $t=\log_P|z|$. Then $z,h$ are nonzero integers and
$$
zh=P,\quad (z+1)h=2(U-1),\quad (z-1)h=2(R-1),\quad
hX_j=d_0(U-1),\quad hX_i=d_0(R-1).
$$
We have $P\ge2^{644}$, $0.29<t\le0.9$, $2^{-51/50}P\le R,U\le P$, $p^v\mid U-1$ and $q^w\mid R-1$. Exchanging the positions negates $z,h$ and preserves $P,t$. Put $A=\max(a,b)$.

## 2. Two verification steps

### Upper bounds on size

For weights $a/v\le u/e$ and $b/w\le u'/e'$ use the local expansions of [HUNDRED_BOUND.md, §2](HUNDRED_BOUND.md). For each $F(Z,H)=\sum c_{ij} Z^iH^j$ with $J=\deg_H F$, the [verifier](check_tenths.py) checks in
$$
(1-T)^J F\left(\pm(2T-1),\,\pm\frac{1-S}{1-T}\right)
$$
that every nonzero term $T^k S^l$ satisfies $ek+ul\ge n$ for the plus sign and $e'k+u'l\ge m$ for the minus sign. The substitutions $(T,S)=(X_j/d_0,R)$ and $(-X_i/d_0,U)$, respectively, give the desired values with cleared factors that are local units. A nonzero value has size at least
$$
R^{n/u}U^{m/u'}\ge 2^{-51W/50}P^W,\qquad W=n/u+m/u'.
$$
At both endpoints of each interval we check
$$
\delta_{ij}=it+j(1-t)-W<0,\qquad \sum |c_{ij}|\,2^{N\delta_{ij}+51W/50}<1
$$
by rational upper bounds. By convexity the inequalities hold throughout the interval, forcing both polynomials in the row to vanish for $P\ge2^N$.

At least one of the three distinct listed primes is outside $\{p,q\}$. The [separation check](check_half.py) excludes common zeros modulo each listed prime with $(2+(z-1)h)(2+(z+1)h)=4RU$ a unit. The possible exception at the origin requires zero integer constants and an invertible linear coefficient matrix modulo that prime. In that case divide both equations by the highest common power of the prime in $z,h$ before reduction to obtain a nonzero vector in the kernel, a contradiction.

In [the symmetric list](reuse_77_6648.json) we take $n=m$ and the same weight twice. In [the mixed list](mixed_tenths.json) each polynomial is specified by $n,m$, filename and zero-based index. Interval endpoints are integers in units of $10^{-5}$. All full covers run from 29000 through 90000.

### Lower bounds on size

For the finite checks orient $a=A>b$. If $P<2^N$, then $p^a<2^N$. Enumerate prime bases $p\equiv1\bmod 2b$ in this range. If $L$ is the binary length of $R$, then $P<2^{L+2}$, so
$$
|U-R|=P^{1-t}<M=2^{\lceil71(L+2)/100\rceil}.
$$
For $s=\lfloor\sqrt[b]{R}\rfloor$ the programs certify $s^b<R-M$ and $(s+1)^b>R+M$. This excludes every possible $U$ with that degree. Both finite checks use GMP integers.

## 3. The lower bound

For $\Lambda\le77/10$ the symmetric list gives $P<2^{6648}$ in 81 intervals with maximum normalized upper bound 0.990. Suppose $\Lambda<77/10$. Any attaining $c/k$ has $100k<13c$ and $10c<77k$ with $\gcd(c,30)=1$. If $c\le276$, then $k\le35$, and [direct enumeration](check_tenths.py) gives no such pair. Hence $A\ge277$.

The [finite check](tenths_tail.cpp) marks all possible attaining degrees through the largest $c$ with $5^c<2^{6648}$. It covers all coprime pairs $a>b\ge7$ prime to 30 with at least one marked degree. Here $p<2^{24}$ because $6648=24\cdot277$. The [log](tenths_tail.log) records 1,415,433 root intervals with no survivors. This proves $\Lambda\ge77/10$.

## 4. Equality

One degree is divisible by 77. The [second finite checker](seventh_tail.cpp) considers degrees $c$ prime to 30 with $6k_c<c$, where $k_c=\lceil4c/31\rceil$. It requires $10c\ge77k_c$ for at least one degree, coprimality of the degrees and $7\mid ab$. For the equality runs it additionally requires $77\mid a$ or $77\mid b$. These are necessary filters, so retaining extra cases is harmless.

The equality runs give $P\ge2^{6648}$ for $A\ge277$ (any degree $\ge6648$ already suffices trivially), and $P\ge2^{24A}$ for $77\le A\le276$. Thus $A<277$ and the sole attaining pair is $(77,10)$, since $154$ is even and $231$ is divisible by 3. For the other degree and initial multiplicity we have
$$
\gcd(d,2310)=1,\qquad 6k<d\le77k/10,\qquad 7\le d\le276.
$$
This leaves 55 degrees. Orient the local argument so that $a=77$ throughout the next table. For each row the verifier checks the largest possible $d/k$ in the indicated range, then uses that weight with $77/10$ to prove $P<2^N$. The finite checks always orient the larger degree first.

| Range of $d$ tested | Maximum $d/k$ | $N$ | Full cover rows | Excluded $d$ by lower size bound |
| --- | ---: | ---: | ---: | --- |
| 7–276 | 223/29 | 5352 | 82 | 223–276 since $24A\ge5352$ |
| 7–222 | 169/22 | 4800 | 84 | 169–222 |
| 109–168 | 137/18 | 3700 | 77 | 127–168 |
| 109–126 | 113/15 | 3375 | 75 | 113–126 |
| 109–112 | 109/15 | 3270 | 64 | 109–112 |

See [finite logs](seventh_tail.log). The remaining degrees are
$$
13,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107.
$$
They give 50 pairs $(d,k)$ under the displayed filter. Existence for any pair remains open.

## 5. The seventh-power case

Suppose $7\mid ab$ and $\Lambda\le31/4$. If $A<77$ the degree filters leave precisely $(31,7),(49,31)$ in decreasing order. The first two finite runs give $P\ge2^{930}$ for these two pairs and $P\ge2^{1848}$ for $A\ge77$ (trivial for $A\ge1848$).

* For $A\ge77$ the two weights $31/4,31/4$ at $N=1848$ leave only $0.433<t<0.497$ or $0.504<t<0.564$. This includes every equality case in §4.
* For $A<77$ orient $b=7$ or 49, so $b/w\le7$. The weights $31/4,7$ at $N=930$ leave only $0.384<t<0.494$ or $0.507<t<0.616$. The [additional seventh-root rows](seventh_root.json) reduce this to
$$
t\in(0.41882,0.494)\cup(0.507,0.58085)
\quad\text{with}\quad
t\notin[0.44462,0.44532]\cup[0.55414,0.55590].
$$

For the latter rows put $\xi=q^{b/7}$. Its order modulo $p$ is 7, so $p^v\mid\Phi_7(\xi)$ where $\Phi_7(X)=1+X+\cdots+X^6$. As in [the fifth-root construction](HUNDRED_BOUND.md), for each polynomial $F(Z,H,X)$ with $I=\deg_Z F$, $J=\deg_H F$, check
$$
(X^7-S)^I F\left(\frac{X^7+S-2}{X^7-S},X^7-S,X\right),
\qquad (1-T)^J F\left(1-2T,\frac{X^7-1}{1-T},X\right).
$$
In the first polynomial, the coefficient of $S^l$ for $31l<n$ is divisible by $\Phi_7^{\lceil(n-31l)/4\rceil}$. At $X=\xi,S=R$ this gives valuation at least $an/31$ at $p$ since $p\nmid h$. In the second, each term $T^k X^r$ satisfies $7k+7r\ge m$. At $T=-X_i/d_0,X=\xi$ the valuation at $q$ is at least $bm/49$ since $w\ge b/7$ and the clearing factor is a unit.

Take $W=n/31+m/49$ and replace $\delta_{ij}$ by $it+j(1-t)+r/7-W$ for a term $Z^iH^jX^r$. The [exact check](check_cyclotomic.py) uses the ceiling of the exponent of 2 in §2 for each term. The row polynomials must vanish. Each row gives one prime $\ell\le13$, different from both bases. Exhausting $X\ne0$, $X^7-H\ne0$, $(Z+1)H=2(X^7-1)$ modulo $\ell$ excludes every common zero, whereas $(\xi,h,z)$ would provide one.

## 6. Reproduction

From repository root, use Python 3 with python-flint and GNU C++17 with GMP. Keep assertions enabled.

~~~sh
python3 check_tenths.py > /tmp/tenths.out
diff -u check_tenths_all.log /tmp/tenths.out
g++ -std=c++17 -O3 -Wall -Wextra tenths_tail.cpp -lgmpxx -lgmp -o /tmp/tenths_tail
/tmp/tenths_tail > /tmp/tenths_tail.out
diff -u tenths_tail.log /tmp/tenths_tail.out
g++ -std=c++17 -O3 -Wall -Wextra seventh_tail.cpp -lgmpxx -lgmp -o /tmp/seventh_tail
/tmp/seventh_tail > /tmp/seventh_tail.out
diff -u seventh_tail.log /tmp/seventh_tail.out
~~~

These commands cover the new steps. Earlier reductions have separate instructions. This does not exclude all seventh powers, prove strict inequality at 77/10 or resolve the general problem.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument, generated the certificates and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
