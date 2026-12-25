# A single possible degree pair at equality in the 23/3 bound

25 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers, $X_i=x+i$ and $Y_i=y+i$. Assume $X_i$ and $Y_i$ have the same set of prime divisors for $0\le i\le2$. At two distinct positions write
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b
$$
for primes $p,q$ and positive integers $a>b$. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$, $\Lambda=\max(a/v,b/w)$ and $P=R+U-2$.

**Proposed result.** Assuming the earlier arguments through [EQUALITY_BOUND.md](EQUALITY_BOUND.md), we have $\Lambda\ge23/3$. Equality forces
$$
 \boxed{(a,b,v,w)=(23,15,3,2),\qquad 2^{920}\le P<2^{1332}.}
$$
In fact $p\ge2^{40}$, $p\equiv1\bmod6$ or $1\bmod10$, and $q\equiv1\bmod46$. For $z=2X_j/(j-i)-1$ and $t=\log_P|z|$, the remaining windows are
$$
 \boxed{0.44<t<0.495\quad\text{or}\quad0.505<t<0.55.}
$$
The [third-position inequality](EQUALITY_BOUND.md#4-third-position-multiplicities) $E_{8,40}>P^{1/10}$ also applies. The subsequent [cyclotomic argument](CYCLOTOMIC_BOUND.md) excludes the remaining case. All claims about degree pairs here are restricted to equality and two prime-power ratios.

## 1. From four cases to five finite searches

The [input list](equality_cases.log) gives four quadruples and $0.29<t\le0.9$. It also supplies lower limits on the first base. In [EQUALITY_BOUND.md, §3](EQUALITY_BOUND.md) the sieves cover all earlier bins of $p$, so for $a=23$ we may start at $p=2^{34}$, and for $a=30,38$ at $p=2^{36}$. The lower bound on $P$ alone would not justify dropping the preceding bin.

Both orders exceed two, with $\operatorname{ord}_p(q)\mid b$ and $\operatorname{ord}_q(p)\mid a$ by [ORDER_BOUND.md, §§1–2](ORDER_BOUND.md). Hence $\gcd(b,p-1)>2$ and $\gcd(a,q-1)>2$. For degrees 22, 23 and 38 this forces the opposite prime to be 1 modulo 22, 46 and 38 respectively, since both primes are odd. For 15 it must be 1 modulo 6 or 10. For 30 we only use oddness in the sieve. We allow composite bases throughout.

Write $\gamma=a/b$ and $h=q^b-p^a$. From $zh=P$, $|h|<P^{0.71}$, $R>P/4$ and $P\ge2^{782}$,
$$
 |h|/R < 4P^{-0.29}<2^{-96},\qquad
 |q-p^\gamma|\le |h|/R^{1-1/b}<4P^{1/b-0.29}<2^{-92}.
$$
The second estimate uses the term $(p^\gamma)^{b-1}$ in the divided difference of the two $b$th powers. Also $q\mid R-1$ and $p\mid U-1$ by the position equations. These are all the tests needed after the progression restrictions.

In the table $p\equiv1\bmod M$ and $q\equiv1\bmod K$. The search starts at $2^{s_0}$ and includes every such $p$ with $p^a<2^N$. Endpoints in the code are exclusive. When $a\mid N$ the upper endpoint is $2^{N/a}$, otherwise it is $\lfloor 2^{N/a}\rfloor+1$.

| $(a,b)$ | $M$ | $K$ | $s_0$ | $N$ | Progression inputs | Exact root checks | Relative gap below $2^{-96}$ | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [23,22](secant23.log) | 22 | 46 | 34 | 1044 | 2,096,813,280,890 | 62,390 | 0 | 0 |
| [30,23](secant30.log) | 46 | 2 | 36 | 1332 | 503,137,156,014 | 15,184 | 1 | 0 |
| [38,23](secant38.log) | 46 | 38 | 36 | 1596 | 94,115,805,095 | 2,848 | 1 | 0 |
| [23,15](secant6.log) | 6 | 46 | 34 | 920 | 180,388,626,432 | 5,526 | 0 | 0 |
| [23,15](secant10.log) | 10 | 46 | 34 | 920 | 108,233,175,859 | 3,300 | 0 | 0 |

The final two progressions overlap at $p\equiv1\bmod30$. The [two](near30.log) [close pairs](near38.log) each fail both cross-divisibilities. These logs record $a,b,p,q,(R-1)\bmod q,(U-1)\bmod p$ in that order. The [summary checker](secant_cases.py) recomputes these remainders and checks the coverage counts against the [logs](secant_cases.log).

The first two searches reach the previous upper bounds on $P$, since $R<P$. For $(38,23)$ the remaining range must have $P\ge2^{1596}$ and is excluded in §4. For $(23,15)$ the two searches imply $p\ge2^{40}$.

## 2. Computing the curve by integer differences

The [program](secant_sieve.cpp) works in bins $[X,2X)$, $X=2^s$. Within a bin, consecutive blocks each contain $B=2^k$ progression inputs, with the final block possibly shortened. In a group of at most $T$ blocks beginning at $x_0$ define
$$
 F(y)=\frac{(x_0+MBy)^\gamma-1}{K}.
$$
At offset $0\le n<B$ in block $i$ we need $F(i+n/B)$ within $2^{-92}$ of an integer. The direct search for $(38,23)$ takes $B=1$ and $T=32768$. Other rows take $64\le B\le 32768$ and $8\le T\le4096$.

Use the Taylor polynomial of degree six at zero. Put $D=MB$, $L=\lceil(s+1)\gamma\rceil$ and $J=T+1$ in the secant search, $J=T$ in the direct search. The program checks
$$
 2DJ\le X,\qquad 2^{L+36}(DJ)^7\le X^7.
$$
Since $1<\gamma<2$, the absolute binomial coefficients are at most two and decrease after degree one. The omitted tail for $0\le y\le J$ is bounded by $4\cdot 2^L(DJ/X)^7\le2^{-34}$.

Use the scale $S=2^{128-k}$. From $V=\lfloor(S^b x_0^a)^{1/b}\rfloor$, the constant coefficient is $\lfloor(V-S)/K\rfloor$. For subsequent coefficients start at $\lfloor V/K\rfloor$ and successively multiply by
$$
 \frac{(a-(j-1)b)D}{j b x_0},\qquad 1\le j\le6,
$$
truncating toward zero. The multiplier has absolute value below $1/2$, so each scaled coefficient error is below two. The total additional error is at most $14J^6/S<2^{-34}$, including the direct case. The combined error at each node is below $2^{-33}$.

The program evaluates the integer polynomial at $0,\ldots,6$, forms forward differences and advances them by addition. This is exact modulo $2^{128}$ because the seventh difference vanishes. After dividing by $S$ this means values are available modulo $B$. In the direct case the high 64 bits give the fractional part up to the node error and $2^{-64}$, so keeping a circular distance of at most $2^{-26}$ suffices.

## 3. Keeping only the possible offsets in a block

For $B>1$ let $f$ denote the rounded Taylor polynomial divided by $S$ before modular reduction. Write $\Delta$ for the unit forward difference. Within block $i$, the secant has intercept $F(i)$ and slope $\Delta F(i)/B$ per progression step. The code checks by raising to the $b$th power that
$$
 \gamma(\gamma-1)D^2X^{\gamma-2}/(8K)\le1/B,\qquad
 \gamma(\gamma-1)(2-\gamma)D^3 X^{\gamma-3}/(3K)\le2^{-28}.
$$
The second and absolute third derivatives decrease, so these inequalities control the whole group. By the interpolation remainder, the secant lies between the function and the function plus $1/B$.

**Rational approximation.** Take $Q=2^{42}$. Let $H$ and $R_0$ be the floors at scale $Q$ of the fractional parts of $f(i)$ and $\Delta f(i)/B$. Both can be extracted from values modulo $B$. For any true candidate some integer $l$ satisfies
$$
 -2^{-22}\le (H+nR_0)/Q-l\le 1/B+2^{-22}.
$$
Indeed the node errors contribute at most $3\cdot2^{-33}$, the two floors at most $(1+B)/Q$, and the target distance is below $2^{-92}$.

Apply the Euclidean algorithm to $Q,R_0$ until the remainder is at most $Q/B$, tracking the coefficients of $R_0$ starting at 0 and 1. This gives
$$
 dR_0=rQ+c,\quad 1\le d\le B,\quad |c|\le Q/B,\quad \gcd(d,r)=1.
$$
To see this, write each remainder as $D_iR_0-r_iQ$. Consecutive coefficient rows have determinant of absolute value one. The $D_i$ alternate in sign starting with $D_1=1$. At stopping, $d=|D_i|$ and we multiply the row by the sign of $D_i$. The determinant identity gives $Q=d\,\mathrm{prev}+|D_{i-1}|\,\mathrm{rem}$, so $d\le B$ since the preceding remainder exceeds $Q/B$. Also $D_{i-1}r\equiv1\bmod d$ by the alternating determinant. For $d=1$ the only residue is zero.

The integer $z'=dl-rn$ must therefore satisfy
$$
 dH+\min(0,cB)-dQ/B-dQ2^{-22}
 \le Qz'\le
 dH+\max(0,cB)+dQ2^{-22}.
$$
For each such integer the code visits all $0\le n<B$ with $n\equiv-z'D_{i-1}\bmod d$. This is a covering test and allows extra offsets. The lower endpoint uses the integer ceiling, shifting the numerator by $2Q$ before rounding up. All signed products fit in 64 bits since $Q=2^{42}$, $d,B\le2^{15}$ and $|c|B\le Q$.

**Quadratic check.** At each visited offset the code evaluates modulo one
$$
 f(i)+\frac nB\Delta f(i)-\frac{n(B-n)}{2B^2}\Delta^2 f(i).
$$
For the exact nodes the interpolation error is at most $\sup|F'''|/3\le2^{-28}$ by the three-node remainder on $0\le n/B\le1$. The rounded nodes contribute less than $4\cdot2^{-33}$ using the interpolation coefficients. The second difference is read as an ordinary nonnegative value modulo $B$. Indeed $\Delta^2F(i)$ is an average of $F''$ between $i$ and $i+2$, with upper bound $8/B$. A lower bound is $2^{-28}$ in all these bins. For $(23,22)$ use $D\ge22\cdot4096$, $x_0+Dy<2^{47}$ and $\gamma(\gamma-1)>1/25$. For the other two secant cases use $D\ge6\cdot64$, $x_0+Dy<2^{46}$, $2-\gamma<0.7$ and $\gamma(\gamma-1)>0.39$. The node errors leave the second difference strictly between zero and $B$.

The intercept, slope and quadratic coefficient are truncated at 64 fractional bits. The extra error is at most $(1+B+B^2)2^{-64}$. All errors together with the target distance are below $2^{-26}$. The unsigned comparison includes both sides of zero modulo one. Surviving offsets in range are checked by taking the integer $b$th root of $p^a$ and trying it and its successor. At the final shortened block the endpoint check removes excess offsets.

**Diagnostics.** The [audit](audit_secant.cpp) compares 3,656,270 values against independent integer roots with 64 fractional bits. In 39,266 tests it shifts the constant term so a known offset is within $2^{-64}$ of an integer and requires that the scan recover it. The [audit passed](audit_secant.log). Both full searches for $(23,22)$ and $(30,23)$ were also repeated with a different thread count, with identical logs. The proof of coverage uses the bounds above and the full runs.

## 4. Polynomial intervals

Use [EQUALITY_BOUND.md, §2](EQUALITY_BOUND.md) with the degree 23 in the plus chart, interchanging the positions for $(38,23)$. Both $z$ and $h$ change sign in that interchange, preserving $t$. If the second weight is $u/e$, impose $3i+23j\ge n$ and $ei+uj\ge m$ in the two cleared charts respectively. For a nonzero polynomial value the lower bound is $2^{-C}P^W$ with
$$
 W=n/23+m/u,\qquad C=(51/50)W.
$$
For each polynomial $\sum c_{ij} Z^i H^j$, [the checker](check_secant.py) uses the [same exact tests](check_equality.py) at both interval endpoints. All nonzero terms must satisfy $\delta_{ij}=ti+(1-t)j-W<0$ and the sum of $|c_{ij}|2^{N\delta_{ij}+C}$ must be below one. By linearity and convexity this forces simultaneous vanishing of the two polynomials throughout each interval for $P\ge2^N$. The [three-prime check](check_half.py) excludes that vanishing as in the earlier proof.

| Second weight | $N$ | Closed interval covered | Subintervals | Upper bound on sums |
| --- | ---: | --- | ---: | ---: |
| $38/5$ | 1596 | $[0.29,0.9]$ | 90 | 0.987 |
| $15/2$ | 920 | $[0.29,0.44]$ | 17 | 0.974 |
| $15/2$ | 920 | $[0.495,0.505]$ | 1 | 0.862 |
| $15/2$ | 920 | $[0.55,0.9]$ | 20 | 0.979 |

For the first row the search also used polynomials of fixed total-degree parity. In the coefficient of $S^j$ in the two local charts one can impose the larger of the two required vanishing orders in $T$, since the sign change multiplies the whole polynomial by a fixed sign. This lets the search optimize $n,m$ together. Verification checks the two orders directly. The [full log](check_secant.log) gives 128 subintervals and 256 polynomial entries. The first row finishes $(38,23)$. The other three leave precisely the two open windows in the introduction.

## 5. Reproduction

First reproduce [EQUALITY_BOUND.md, §5](EQUALITY_BOUND.md) and its inputs. Use 64-bit GNU C++17 with OpenMP and GMP, Python 3 with python-flint 0.9.0, and assertions enabled. From the repository root run

~~~sh
set -eu
g++ -std=c++17 -Wall -Wextra -O3 -fopenmp secant_sieve.cpp -lgmpxx -lgmp -o /tmp/secant
for code in 23 30 38 6 10
do
    /tmp/secant "$code" > "/tmp/secant$code.log" 2> "/tmp/near$code.log"
    diff -u "secant$code.log" "/tmp/secant$code.log"
    case "$code" in
        30|38) diff -u "near$code.log" "/tmp/near$code.log" ;;
        *) test ! -s "/tmp/near$code.log" ;;
    esac
done
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all audit_secant.cpp -lgmpxx -lgmp -o /tmp/audit_secant
/tmp/audit_secant > /tmp/audit_secant.log
diff -u audit_secant.log /tmp/audit_secant.log
python3 check_secant.py > /tmp/check_secant.log
diff -u check_secant.log /tmp/check_secant.log
python3 secant_cases.py > /tmp/secant_cases.log
diff -u secant_cases.log /tmp/secant_cases.log
~~~

Codes 6 and 10 select the corresponding progressions for $(23,15)$. Visits count the offsets passed to the quadratic test, or all progression inputs in the direct scan. The polynomial files have the format of [EQUALITY_BOUND.md, §5](EQUALITY_BOUND.md). The four rows of §4 use 70, 10, 1 and 11 files respectively. The [first row](secant_bound.log) can also be checked separately with the first call in the script.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo's direction. Independent mathematical review is pending. This leaves the $(23,15)$ case at equality, the range above equality, and the general problem open.
