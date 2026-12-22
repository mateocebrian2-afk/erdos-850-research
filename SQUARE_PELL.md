# Three square patterns and a Pell divisibility test for Erdős #850

22 December 2026 · Partial results proposed for review

Write $P(n)$ for the set of primes of a positive integer. Call $x,y$
partners if they are distinct positive integers with $P(x+i)=P(y+i)$
for $i=0,1,2$. We study the three patterns singled out by
[the two-failure count, Section 5](SHARP_RANK.md#5-which-parity-patterns-remain).
The results below are independent of that proposed asymptotic proof.

Use the cube-free divisor

$$
 D(n)=\prod_{p^e\parallel n} p^{1+((e-1)\bmod 2)}.
$$

Thus $n=D(n)b^2$ with $P(b)\subseteq P(D(n))$. This decomposition
is unique under the cube-free and support requirements. The exponent
of a present prime is 1 or 2 according to parity. This $D$ concerns
one term and differs from the squarefree product parameter used
elsewhere in the repository.

| Case | Condition on $y$ | Term $n=y+k$ | $M$ with $D=D(n)$ | $T$ | $h$ |
|---|---|---|---|---|---|
| A | $y+1=v^2$ | $y+2$ | $D$ | $v$ | $-1$ |
| B | $y+2=v^2$ | $y$ | $D$ | $v$ | $2$ |
| C | $y+2=2v^2$ | $y+1$ | $2D$ | $2v$ | $2$ |

**Finite parameter theorem (computer-assisted).** In every row, if
$D(y+k)\le 10^6$, then $y$ has no partner of any size. No squareclass
hypothesis on the partner is required. The largest $y$ in this
enumeration is $239986169471167$. This is a sparse set of starts.

**Unbounded criterion.** Now fix $x$ and a row. Write $c=1,1,2$
in rows A, B, C respectively. If there are positive integers $t,w$ with

$$
 t^2-c(x+k)w^2=h,\qquad \gcd(w,x+k)=1,
$$

then there is no **larger** partner $y$ in that row with
$(y+k)/(x+k)$ a rational square. In fact for such a square quotient
the hypothesis forces $y+k\mid x+k$. Section 3 gives explicit
infinite progressions of parameters. This criterion does not require
the finite computation.

## 1. Why one fundamental unit suffices

Every row gives
$$
 T^2-Mb^2=h,\qquad P(b)\subseteq P(M).
$$
Here $M$ is nonsquare since two nonnegative squares cannot differ by
2 or by 1 with the smaller one positive in the latter case. Also
$3\nmid M$ since neither $-1$ nor 2 is a square modulo 3.
When $h=2$, $4\nmid M$ by reduction modulo 4. In case C, $D$ is
odd. The coefficient $b$ is odd in all cases by reduction modulo 4.

Let $U+V\sqrt M$ be the fundamental positive integral solution of
$U^2-MV^2=1$. Then

$$
 \frac{(T+b\sqrt M)^2}{|h|}=U+V\sqrt M. \tag{1}
$$

This is a specialization of classical Størmer-type minimal-solution
arguments. Compare [W. Luo, *Integers* 20 (2020), A15, Lemmas 2–3
and the references there](https://math.colgate.edu/~integers/u15/u15.pdf#page=4).
We give the proof to address both parities of $M$ and the possible
odd-index exception.

The left side is an integral unit of norm 1, hence is the $j$-th
power of the fundamental positive unit with $j\ge1$. Its rational
part $R$ satisfies
$$
 R+1=2Mb^2\quad(h=-1),\qquad R-1=Mb^2\quad(h=2).
$$
If $j$ were even, squaring a positive unit $u+z\sqrt M$ would give
$R+1=2u^2$ and $R-1=2Mz^2$. The first case would force $M$ square
and the second $b^2=2z^2$, both impossible.

Write $C_j$ for the Chebyshev polynomial of the first kind. For odd
$j$ put
$$
 F_j(Z)=1+2\sum_{a=1}^{(j-1)/2} C_a(Z).
$$
Then $C_j(Z)-1=(Z-1)F_j(Z)^2$, by substituting
$Z=(s+s^{-1})/2$ and summing the geometric series. Suppose an odd
prime $p$ divides $j$. Let $u$ be the rational part of the unit of
index $j/p$, and put $Z=u$ if $h=2$ and $Z=-u$ otherwise.
Since $C_p$ is odd, $|C_p(Z)-1|$ equals $Mb^2$ or $2Mb^2$
respectively. Every prime of the odd number $F_p(Z)$ thus divides
$M$.

For each such prime $q$, $Z\equiv\pm1\pmod q$ by the Pell equation.
But $F_p(-1)=\pm1$ and $F_p(1)=p$. Hence $q=p$ and
$Z\equiv1\pmod p$. If $p=3$ this is impossible since $3\nmid M$
and $|F_3(Z)|=|1+2Z|>1$. For $p\ge5$,
$$
 F'_p(1)=2\sum_{a=1}^{(p-1)/2} a^2=p(p^2-1)/12\equiv0\pmod p,
$$
so $F_p(Z)\equiv p\pmod {p^2}$ if $p\mid F_p(Z)$.
This would give $|F_p(Z)|\le p$. In fact, for $z=|Z|\ge2$,
$$
 F_p(Z)^2\ge\frac{C_p(z)-1}{z+1}
 \ge\frac{((3/2)z)^p/2-1}{z+1}>p^2.
$$
Here $z+\sqrt{z^2-1}\ge3z/2$. The last lower bound increases in
$z$, and at 2 the inequality holds at $p=5$ and persists with each
increment of $p$. This contradiction proves (1).

In particular, at given $D$ there is **at most one** $y$ in each
row. Compute $b^2=(U+1)/(2M)$ in A or $(U-1)/M$ in B and C.
Require a positive integral square, the specified support for $b$,
and a square $T^2=Mb^2+h$. Recover $y$ by the table, retaining only
positive starts. In C the equation makes $T$ even.

## 2. Divisibility, including solutions with extra primes

If a supported solution $(T,b)$ as above exists and
$t^2-Mz^2=h$ is **any** other positive integral solution, then
$b\mid z$. Indeed its squared unit has odd index $j$ by the same
even-index argument. Apply the polynomial identity with $Z=U$ for
$h=2$ or $Z=-U$ for $h=-1$. Dividing by the corresponding identity
for the fundamental solution gives
$$
 z=b|F_j(Z)|.
$$
No restriction on prime factors of $z$ is needed.

For a matching pair with square quotient at $k$, the supports and
parities agree there, so
$$
 x+k=D a^2,\qquad y+k=D b^2
$$
with the same $D$ and with $a,b$ supported on $D$. An auxiliary
solution from the unbounded criterion gives $z=aw$ and $M=cD$.
Thus $b\mid aw$. Since $b$ is supported on $x+k$, the coprimality
condition gives $b\mid a$. This proves the criterion.

More generally if $y>x$ in this situation, **every** auxiliary
solution must have $b/\gcd(a,b)>1$ dividing $w$.

## 3. Infinite exclusions

These choices give an auxiliary solution directly, for every
integer $r\ge1$. In each line $x$ is the smaller start under test.

| Larger partner pattern | $t$ | $w$ | Smaller start $x$ |
|---|---|---|---|
| A, square quotient at 2 | $7+125r$ | 5 | $(t^2+1)/25-2$ |
| B, square quotient at 0 | $10+343r$ | 7 | $(t^2-2)/49$ |
| C, square quotient at 1 | $10+686r$ | 7 | $(t^2-2)/98-1$ |

In A the quotient $(t^2+1)/25$ is 2 modulo 5. In B and C the
quotient $(t^2-2)/49$ is 2 modulo 7 and it is even in C.
Thus integrality, positivity and coprimality hold throughout.

We can exclude all three rows together on each of the following
subprogressions. Here the tags refer to the polynomial defining $x$
in the preceding table.

| Polynomial | Restriction on $r$ | Other two obstructions |
|---|---|---|
| A | $r\equiv1\pmod3$ | $5\mid x$, $3\mid x+1$ |
| B | $r\equiv3\pmod{33}$ | $11\mid x+2$, $3\mid x+1$ |
| C | $r\equiv10\pmod{15}$ | $3\mid x+2$, $5\mid x$ |

The divisibilities follow by substitution. At an odd prime dividing
$x+2$, case A requires $-1$ to be a square, impossible at 3 or 11.
At an odd prime dividing $x$, case B requires 2 to be a square,
impossible at 5. At an odd prime dividing $x+1$, case C requires
2 to be a square, impossible at 3. Combine the two obstructions with
Section 2 for the remaining row.

Thus **no larger partner on any of these subprogressions realizes
any of the three patterns with the indicated square quotient**.
The argument leaves pairs outside that list open. In particular,
a global density estimate cannot by itself rule out the exceptions
on these sparse sequences.

## 4. Finite computation and audit

Compile with GMP and run from the repository root with Python 3.9+
and assertions enabled.

```sh
g++ -O3 -std=c++17 pell_scan.cpp -lgmpxx -lgmp -o pell_scan
python3 pell_check.py | diff -u pell_check.log -
```

[The scanner](pell_scan.cpp) loops over $2\le M\le2\cdot10^6$.
It requires cube-free $M$, no factor 4, and each odd prime to
admit $h$ as a square. These follow from Section 1. Above $10^6$
only even $M$ in C are used. For each eligible nonsquare the usual
[continued fraction algorithm for Pell's equation](https://dummit.cos.northeastern.edu/teaching_sp21_4527/4527_lecture_08_pells_equation_part2.pdf)
gives the least positive unit of norm 1. More explicitly start
$m=0,d=1,a=\lfloor\sqrt M\rfloor$. After processing each partial
quotient replace $m$ by $da-m$, then $d$ by $(M-m^2)/d$.
The norm of the convergent after $j$ partial quotients is $(-1)^j d$,
by the convergent determinant identity and the complete quotient
$(\sqrt M+m)/d$. Every positive solution of norm 1 is a convergent
since its approximation error is below $1/(2V^2)$. Stop at the first
positive sign with $d=1$. The initial floor is checked by integer
squaring. Convergent numerators and subsequent square tests use
arbitrary-precision integers. Section 1 gives the exact recovery test.

[The verifier](pell_check.py) checks each output by direct trial
division and compares with a separate enumeration by $v$ for
$y\le10^6$ (2,703 tagged starts). The full results are in
[the log](pell_check.log).

| Case | Count | With $b>1$ | Largest start |
|---|---:|---:|---:|
| A | 1,107 | 126 | 46,598,617,437,123 |
| B | 1,058 | 67 | 239,986,169,471,167 |
| C | 750 | 49 | 12,141,494,448 |

There are 2,912 distinct starts among 2,915 tagged entries. For
each, test arbitrary partners $x$ by the
[affine congruence method](SHARP_RANK.md#6-a-finite-exclusion-with-unbounded-partner)
using [the existing implementation](sharp_checks.py). Use the three
pairwise distinct squareclasses $d_i$ of $(x+i)/(y+i)$ as required
by the [Størmer pair argument](PAIRWISE_SUPPORT_RANK.md).
At each odd prime of another term the quotient must be 1. At an
external prime try the same residue of $x$ across all three positions,
projecting the equations to the 2-part of the group order. Hold the
choice at one external prime fixed during the other tests. Try 5,
13, 17 and 41 as fixed primes in turn, omitting the fixed condition
when that prime divides the triple. Each round can independently
disprove a match.

For even $y$, also require $x+1\equiv d_1(y+1)\pmod8$, since both
middle terms are odd. An endpoint thus forced to be 2 modulo 4 must
have odd valuation parity at 2. At the endpoint its valuation parity
is that of the corresponding term of $y$ toggled if $2\mid d_i$.

One start needs a further step. At $y=124998$ the only surviving
class triple is $(41666,2551,1)$. It forces $x\equiv0\pmod8$.
Since $y+2=2^3 5^6$, we have $x+2=2\cdot5^e$ with $e>0$.
Now $251\mid y$ forces $5^e\equiv1\pmod{251}$. The order is 25,
as $5^{25}\equiv1$ but $5^5\not\equiv1$. Thus $5\mid e$ and
$11\mid x$ since $5^5\equiv1\pmod{11}$. This contradicts $11\nmid y$.

Prepared with ChatGPT at the request of Luis Cebrian Fraile for the
project directed by Mateo Cebrian Fraile. Independent verification
and assessment of priority are pending. Erdős #850 remains open.
