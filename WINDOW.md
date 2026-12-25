# A strict bound above 38/5 and restrictions through 31/4

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers. Write $X_i=x+i$ and $Y_i=y+i$, and assume that $X_i,Y_i$ have the same prime divisors for $0\le i\le2$. At two distinct positions suppose
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
with prime bases and positive exponents. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$, $D=\max(a,b)$, $P=R+U-2$ and $\Lambda=\max(a/v,b/w)$. At the remaining position $k$ write $A=X_k$, $B=Y_k$ and
$$
 E_{m,l}=\frac{A}{\gcd(A,B^m)}\frac{B}{\gcd(B,A^l)}.
$$

**Proposed theorem.** Under these hypotheses
$$
 \boxed{\Lambda>38/5.}
$$
In the entire remaining range $\Lambda\le31/4$, all of the following are necessary.

* The bases are odd, $P\ge2^{644}$, $\min(a/v,b/w)>6$, and $\gcd(a,b)=1$.
* The orders $\operatorname{ord}_p(q)$ and $\operatorname{ord}_q(p)$ exceed two. They divide $b$ and $a$ respectively, so they are coprime. In particular neither base can be 3.
* At the third position we have both
$$
 \boxed{E_{4,20}>P^{1/4},\qquad E_{6,30}>P^{3/20}.}
$$

This extends the [proposed strict bound above 15/2](PAIR_BOUND.md) and relies on that proof and its inputs. The strict bound below uses the height and polynomial tests of §§1–4. The third-position tests in §6 give additional constraints on what remains. This work does not exclude the whole interval through $31/4$ or establish that arbitrary matches have two prime-power ratios.

## 1. Starting ranges

Assume $\Lambda\le31/4$. By [PAIR_BOUND.md, §§1–5](PAIR_BOUND.md), $15/2<\Lambda$, $D\ge23$, the primes are distinct, and $P\ge2^{368}$ for odd bases or $P\ge2^{2500}$ with one even base. For $d=j-i$, $z=2X_j/d-1$, $h=U-R$ and $t=\log_P|z|$, we have
$$
 zh=P,\quad hX_i=d(R-1),\quad hX_j=d(U-1),\quad
 2R=2+(z-1)h,\quad 2U=2+(z+1)h .
$$
Here $|h|\ge2$, $P/4<R,U\le P$, $R/3<U<3R$. By [SEVEN.md, §§1–3](SEVEN.md), $\min(|z|,|h|)\ge(P/4)^{4/31}/2$. Thus $0.1\le t\le0.9$, $|z|,|h|\ge512$ and $R,U\ge 2^{-51/50}P$. Swapping the two selected positions negates both $z,h$ and preserves $P,t$.

### Excluding an even base

Take $p=2$, so $a\ge2498$. We have $2^{v-1}\mid q^b-1$ and $v\ge4a/31$. As in [HALF_BOUND.md, §1](HALF_BOUND.md), the difference-of-squares formula for the valuation gives
$$
 4a/31-1\le\log_2(q+1)+\log_2 b,\qquad q^b<2^{a+2},\qquad b<a+2.
$$
For $b\ge9$ this forces $a(4/31-1/9)<2+2/9+\log_2(a+2)$, false at 2498 and thereafter by differentiation. For $b=8$ it gives $a/248<2+2/8+3$, also impossible. The [even-base audit](audit_half.py) excludes $2498\le a<12000$ for all $1\le b\le7$. Hence $P\ge2^{12000}$.

If $b=7$, then $q-1=K2^{v-1}$ with $K$ a positive integer. Now
$$
 |K^7-2^{a-7(v-1)}|
 \le\frac{7q^6+|h|}{2^{7(v-1)}}<\frac12.
$$
Indeed $q^6\le P^{6/7}$, $|h|\le P^{9/10}$ and the denominator is at least $2^{-7}(P/4)^{28/31}$. A negative exponent gives distance at least $1/2$. Otherwise equality of integers forces $(q-1)^7=2^a$. This gives $2^a\equiv-1\bmod q$, whereas $q\mid2^a-1$ by the position equations. Thus $b\le6$. Row 2 of §2 excludes this case as well.

## 2. Four polynomial tests

Each row excludes $P\ge2^N$ under the bounds $a/v\le L=u/e$, $b/w\le M=u'/e'$ and the stated restrictions. In row 1 orient the smaller normalized exponent second. In row 2 the even base is first.

| Row | $L,M$ | $N$ | Bases | $t$ covered | Intervals | Polynomials | Upper bound on sums |
| ---: | --- | ---: | --- | --- | ---: | ---: | ---: |
| 1 | $31/4,6$ | 368 | odd | $[0.1,0.9]$ | 15 | 30 | 0.984 |
| 2 | $31/4,6$ | 12000 | $p=2$ | $[0.1,0.9]$ | 10 | 20 | 0.814 |
| 3 | $31/4,31/4$ | 368 | odd | $[0.1,0.29]$ | 2 | 4 | 0.969 |
| 4 | $38/5,38/5$ | 1216 | odd | $[0.29,0.9]$ | 80 | 160 | 0.985 |

The [checker](check_window.py) combines the unequal orders of [PAIR_BOUND.md, §4](PAIR_BOUND.md) with the even-base loss of [HALF_BOUND.md, §2](HALF_BOUND.md). For an integer polynomial $F=\sum c_{ij} Z^iH^j$ of $H$-degree $J$, form
$$
 (1-T)^J F\left(\pm(2T-1),\ \pm\frac{1-S}{1-T}\right).
$$
For every nonzero $T^iS^j$ require $ei+uj\ge n$ for the plus sign and $e'i+u'j\ge m$ for the minus sign. Evaluate at $(X_j/d,R)$ and $(-X_i/d,U)$ respectively. The factors $1-T$ are units at the relevant primes. For odd $p$ the valuation is at least $an/u$. For $p=2$ use $i(v-1)+ja\ge(4a/31-1)(i+(31/4)j)\ge an/u-n/e$. The other prime gives $bm/u'$. Thus any nonzero value satisfies
$$
 |F(z,h)|\ge 2^{-C}P^W,\qquad W=n/u+m/u',\qquad C=(51/50)W+\mathbf1_{p=2}n/e.
$$
At both ends of each interval the checker verifies
$$
 \Delta_{ij}=ti+(1-t)j-W<0,\qquad \sum |c_{ij}|\,2^{N\Delta_{ij}+C}<1.
$$
Linearity and convexity extend these tests throughout the interval. For $P\ge2^N$ the triangle inequality forces both supplied polynomials to vanish. For three distinct odd primes the [separation check](check_half.py) rules out a common residue with $4RU$ a unit, except possibly the origin when both constants are exactly zero and the linear parts have invertible matrix. In this exception divide by the smaller common prime power of $z,h$ before reducing, which contradicts invertibility. At least one of the three primes is outside $\{p,q\}$.

Rows 1–3 and §1 now give odd bases, $t>0.29$ and $\min(a/v,b/w)>6$. In particular both degrees are at least 7. We use row 4 only after the finite search.

## 3. Coprimality, near integers and a first order restriction

If $g=\gcd(a,b)\ge4$, factoring a difference of $g$th powers gives $|h|\ge(P/4)^{3/4}$, contrary to $|h|<P^{0.71}$.

For $3\mid g$ write the two powers as $C^3,E^3$ with $E>C$ after reordering, and set $l=E-C$, $S=E^2+EC+C^2$. The crucial extra congruence uses $h=lS\mid2(C^3-1)$. Since $S$ is odd, $C^3\equiv E^3\equiv1\bmod S$. Thus
$$
 l^2=S-3EC,\qquad l^6\equiv-27\bmod S.
$$
It follows that $S\le l^6+27\le28l^6$. Consequently
$$
 |h|\ge S^{7/6}/28^{1/6}\ge (P/4)^{7/9}/28^{1/6}>P^{0.71}.
$$
The last comparison already holds at $P=2^{368}$.

For $2\mid g$ use the square argument of [HALF_BOUND.md, §3](HALF_BOUND.md). With $R=C^2,U=E^2$, $E>C$, put $s=E+C$, $l=E-C$. Then $s\mid 2(l^2-4)$ because $sl\mid2(C^2-1)$ and $2C=s-l$. If $l\ne2$, then $s\le2l^2$ and $|h|\ge(P/4)^{3/4}/\sqrt2>P^{0.71}$. If $l=2$, the divisibilities $q\mid C^2-1$ and $p\mid E^2-1$ give $q=p=3$, impossible. This proves $\gcd(a,b)=1$.

Order by $a>b$. Then
$$
 |q-p^{a/b}|\le |h|/R^{1-1/b}<4P^{1/7-0.29}<2^{-52}.
$$
The two position equations give $p^v\mid q^b-1$ and $q^w\mid p^a-1$. For the finite search suppose $a\le99$ and $p>b$. Since $U>R/3$, we have $q>p$. If the order of $q$ modulo $p$ were at most two, $q\equiv\sigma\bmod p$ for $\sigma=\pm1$ with $\sigma^b=1$. The divided difference of $X^b$ at $q,\sigma$ is a unit modulo $p$, so $q-\sigma=Kp^v$ for a positive integer $K$. This would imply
$$
 |K^b-p^{a-bv}|
 \le\frac{b(q+1)^{b-1}+|h|}{p^{bv}}
 \le9bR^{-1/31}+4P^{0.71-28/31}<1/2.
$$
Indeed $(1+1/q)^{b-1}<3$, $U<3R$, $v\ge4a/31$, and $1-4b/31-1/b\le-1/31$ for $b\ge7$. Use $R>2^{366}$ and $b\le99$ in the last comparison. A negative exponent gives distance at least $1-1/p$. Otherwise equality of integers forces $b\mid a$, impossible. Hence $\gcd(b,p-1)>2$ whenever this filter is used. Below we remove the size conditions after establishing the higher minimum height.

## 4. Finite ranges and conclusion of the strict bound

The [degree enumeration](window_cases.py) deliberately keeps a superset, requiring $b\nmid a$ but allowing other common factors. It enumerates $23\le a\le99$, $7\le b<a$, $6<a/v\le31/4$, $6<b/w\le31/4$ and $15/2<\Lambda$. The bounds $v,w\le16$ follow from $6v<a\le99$ and $6w<b$. If the pair permits $\Lambda\le38/5$, use $N=1216$ for $a<53$ and $N=1590$ for $a\ge53$. Otherwise take $N=644$. The larger search for the last group of high degrees that permit $\Lambda\le38/5$ gives extra information even though $1216$ would suffice for row 4. The split at 53 comes from the least numerator strictly between $15/2$ and $38/5$ with integer denominator, namely $53/7$. At equality the smallest numerator is 38.

| $N$ | Pairs | Pair and first-prime combinations after filtering | Exact root checks | Survivors |
| ---: | ---: | ---: | ---: | ---: |
| 644 | 903 | 36,361,506 | 95,133 | 0 |
| 1216 | 34 | 1,393,358,837 | 90,665 | 0 |
| 1590 | 510 | 699,962,319 | 1,020,724 | 0 |

For $P<2^N$ the [integer sieve](window_sieve.cpp) checks odd primes in the bins $[2^s,2^{s+1})$ for $\lfloor366/a\rfloor\le s<\lceil N/a\rceil$. It omits the order filter if $p\le b$. It implements [PAIR_BOUND.md, §3](PAIR_BOUND.md) with the following updated error bounds. For $s<16$ the program uses exact roots directly. Otherwise put $\gamma=a/b<15$, $k=\min(16,\lfloor(s+1)/2\rfloor)$, $x_0=2^k\lfloor p/2^k\rfloor$ and $d_0=p-x_0$. Use
$$
 Q=\lceil(s+1)\gamma\rceil,\quad J=\lceil(Q+40)/(s-k)\rceil,\quad
 L=64\lceil(k(J-1)+32)/64\rceil.
$$
The absolute binomial coefficients are at most $2^{15}$ by comparison with the integer case through 15 and the decreasing ratio thereafter. The omitted Taylor tail starting at $J$ is at most $2^{Q+16-J(s-k)}\le2^{-24}$. The scaled coefficients start at $\lfloor(2^{Lb}x_0^a)^{1/b}\rfloor$ and use multiplication by $(a-(j-1)b)/(jbx_0)$ with truncation towards zero. The absolute multiplier is at most $15/2^{16}<1/2$. Each scaled error is below 2. Hence the total rounding error is below $2J\,2^{k(J-1)-L}\le2^{-24}$ since $J<128$. Including $2^{-52}$ still gives less than $2^{-16}$. The leading 16 fractional bits must therefore be all zeros or all ones. The fixed-point Horner evaluation computes those bits modulo $2^L$ with unsigned limbs.

The exact tests check the floor of $p^{a/b}$ and its successor. Composite odd second bases are allowed. The program requires $q\mid R-1$, $g=|q^b-R|\ge2$, $gp\mid2(q^b-1)$ and $gq\mid2(R-1)$, necessary for either distance. The [row log](window_sieve.log) lists $a,b$, inclusive and exclusive bin bounds, filtered combinations, exact checks and survivors. An [implementation audit](audit_window.cpp) compares 46,785 sample points to exact roots at 64 fractional bits. Exhaustiveness relies on the integer error bounds and enumeration.

For $D\ge100$ the [tail search](window_tail.py) excludes $P<2^{1590}$. Indeed $p<2^{1590/100}<2^{16}$ and $a<1590$. The six-unit window of [HALF_BOUND.md, §1](HALF_BOUND.md) applies because $|h|q\le2(R-1)$ and $R<3U$. The search tests 11,210,440 root intervals across 87,658 first powers and leaves zero survivors.

Thus $P\ge2^{644}$ throughout. Were $\Lambda\le38/5$, we would have $P\ge2^{1216}$ at every degree. Row 4 of §2 contradicts this, proving the strict bound **including exclusion of equality**.

With $\Lambda>38/5$ and coprimality imposed, [the count](window_cases.log) leaves 662 possible degree pairs through $D=99$, including 88 through $D=52$. These counts describe the numerical constraints before testing bases at higher heights. There is no upper bound of 99 on $D$ in the remaining problem.

## 5. The order restriction in both directions, without a degree cutoff

Use either orientation, now with $P\ge2^{644}$. Put $X=\log_2 R>642$. Since $b\le\log_2 P<X+2$, we have $2b\le R^{1/61}$ by checking $2(X+2)\le2^{X/61}$ at 642 and comparing logarithmic derivatives thereafter.

Suppose $\operatorname{ord}_p(q)\le2$ and take $\sigma$ as in §3. Write $c=\nu_p(b)$, so $p^c\le b$ and $v>c$. For odd $p$,
$$
 \nu_p(q^b-\sigma^b)=\nu_p(q-\sigma)+c.
$$
Indeed raising units congruent modulo $p$ to an exponent prime to $p$ preserves the difference valuation by the divided difference, and each raising to $p$ adds one by the binomial expansion. Hence $q-\sigma=Kp^{v-c}$ with $K\ge1$. This gives
$$
 |K^b-p^{a-b(v-c)}|
 \le 3b(1+1/q)^{b-1}b^b R^{1-4b/31-1/b}
   +4b^b R^{0.71-4b/31}.
$$
For $b\ge8$ the first term is at most $R^{1-4b/31-1/b+(b+1)/61}$ since $3b\,2^{b-1}b^b\le (2b)^{b+1}$. The exponent is below $-0.009$ at 8 and decreases thereafter. For $b=7$ we have $q^7>P/4$, so $(1+1/q)^6<2$ and the first term is at most $42\cdot7^7 R^{-10/217}<1/4$. For every $b\ge7$ the second term is at most $4R^{0.71-b(4/31-1/61)}<1/4$. Thus the distance is below $1/2$. Exactly as in §3 this contradicts coprimality. Swapping positions proves the other order restriction, with no bound on either degree.

## 6. Two simultaneous multiplicity tests

Use the normal orientation and the third chart in [JOINT_CHANGES.md, §§1–3](JOINT_CHANGES.md). In this section $m,l$ are the multiplicity thresholds. Put $K=\gcd(A,B^m)$ and $V=\gcd(B,A^l)$. At every common prime let $e,f$ denote their valuations. We have $e\le mf$, $f\le le$. In the cleared third chart require $mi+j\ge r$ and $i+lj\ge s$ on every term. With
$$
 \xi=\frac{lr-s}{ml-1},\qquad \psi=\frac{ms-r}{ml-1}
$$
both nonnegative, every term satisfies
$$
 ie+jf=\frac{le-f}{ml-1}(mi+j)+\frac{mf-e}{ml-1}(i+lj)\ge \xi e+\psi f .
$$
This avoids double counting common primes. The extra factor on a nonzero evaluation is at least $2^{-E_2}K^\xi V^\psi$, where $E_2=0$ at the centre and $E_2=\max(J,\xi+\psi)$ at an endpoint, by the denominator analysis in that argument.

Suppose $E_{m,l}\le P^\eta$. Then $K^\xi V^\psi\ge A^\xi B^\psi P^{-\eta\max(\xi,\psi)}$. Use local order at least $n$ at weight $31/4$ in each selected chart. Since $A=|z|$ at the centre, $A\ge 2^{-51/50}|z|$ at an endpoint and $B\ge2^{-21/10}P^{1+t}$, the tests in §2 now use
$$
 W=8n/31+t\xi+(1+t)\psi-\eta\max(\xi,\psi),\qquad
 C=(51/50)(8n/31)+(21/10)\psi+E_2+\mathbf1_{k\ne1}(51/50)\xi.
$$

The [third-position checker](check_jointwin.py) uses $N=644$, covers $[0.29,0.9]$ and applies [the three-prime initial-form test](check_faces.py) of [HALF_BOUND.md, §§4–5](HALF_BOUND.md). This uses support equivalence at the third position and tests all possible positive ratios of the two valuations at a singular residue. Each row contradicts the assumed upper bound on the corresponding product.

| $m,l$ | $\eta$ | Third position | Intervals | Polynomials | Upper bound on sums |
| --- | --- | --- | ---: | ---: | ---: |
| 4, 20 | $1/4$ | Centre | 6 | 12 | 0.977 |
| 4, 20 | $1/4$ | Endpoint | 7 | 14 | 0.983 |
| 6, 30 | $3/20$ | Centre | 11 | 22 | 0.984 |
| 6, 30 | $3/20$ | Endpoint | 14 | 28 | 0.983 |

In particular some prime must have $\nu_\ell(A)>6\nu_\ell(B)$ **or** $\nu_\ell(B)>30\nu_\ell(A)$. The product estimate does not force both types of change. If every prime stays within both thresholds, then $\Lambda>31/4$.

## 7. Reproduction

Use Python 3, python-flint 0.9.0, assertions enabled, and 64-bit GNU C++17 with GMP. First reproduce the inputs cited in [PAIR_BOUND.md](PAIR_BOUND.md), including the earlier even-base audit. To reproduce this step run the following from the repository root.

~~~sh
python3 window_cases.py > /tmp/window_cases.log && diff -u window_cases.log /tmp/window_cases.log
python3 window_cases.py --input > /tmp/window-pairs.txt
g++ -std=c++17 -O3 -Wall -Wextra window_sieve.cpp -lgmpxx -lgmp -o /tmp/window_sieve
/tmp/window_sieve < /tmp/window-pairs.txt > /tmp/window_sieve.log && diff -u window_sieve.log /tmp/window_sieve.log
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit_window.cpp -lgmpxx -lgmp -o /tmp/audit_window
/tmp/audit_window < /tmp/window-pairs.txt > /tmp/audit_window.log && diff -u audit_window.log /tmp/audit_window.log
python3 window_tail.py > /tmp/window_tail.log && diff -u window_tail.log /tmp/window_tail.log
python3 check_window.py > /tmp/check_window.log && diff -u check_window.log /tmp/check_window.log
python3 check_jointwin.py > /tmp/check_jointwin.log && diff -u check_jointwin.log /tmp/check_jointwin.log
~~~

The search used integer kernels and scaled lattice reduction. Verification only needs the supplied coefficients. Each file stores integer triples $[i,j,c_{ij}]$ and rows with endpoints in units of $10^{-5}$, two polynomial records and three primes. Indices start at zero within each file. For §2 the files win_N_uprime_index.json store $[u,e,u',e',N,\mathrm{loss}]$, with loss 1 only in row 2. Records give $[n,m,\mathrm{index}]$. Row 4 uses 43 files numbered 0 through 42. Each other row uses one file. For §6 the four jw files give $[m,l,644,100\eta,z_0]$ with $z_0=0$ at the centre and 3 at an endpoint. Their records give $[n,r,s,\mathrm{index}]$. The rational tests round powers of two upwards. The lower clamp on very negative exponents in §2 only increases the sums.

[Polynomial checks](check_window.log) · [Third-position checks](check_jointwin.log) · [Tail search](window_tail.log) · [Sample audit](audit_window.log)

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo's direction. Independent mathematical review is pending. The range $38/5<\Lambda\le31/4$ remains open in general, as does the full problem.
