# Stage 93 — A factor of at least 16/3 throughout the square region

This is a partial result on Erdős #850. A **match** consists of integers
$0<x<y$ with the same prime divisors for $x+i$ and $y+i$ separately
at each $i=0,1,2$. Write

$$
X=x+1,\quad Y=y+1,\quad P=y(y+1)(y+2).
$$

At a prime of the common support at position $i$, let
$r=\nu_p(x+i)>0$ and $s=\nu_p(y+i)>0$.

## Main results

For every match with $X\ge 2^{27}$ and $Y\ge X^2$,

$$
\boxed{\text{some occurrence satisfies }3s\ge16r.}
$$

The formal statement is [`Stage93.rise93`](Square93.lean). It implies
$17s>90r$ at that occurrence, as checked by `Stage93.above90`. This
covers $X^2\le Y<X^{27/10}$ as well as all greater heights. There is
no hypothesis on the number of primes. The stronger bound $13s>72r$
from [Stage 92](../stage92/README_ETAPA92.md) still applies at the cube.

If the maximum is **exactly** $16/3$, [Boundary93](Boundary93.lean)
proves that the following necessary conditions hold simultaneously.

| Quantity | Restriction |
|---|---|
| Total excess $E$ defined below | $4$, $5$ or $6$ |
| Lower center | $2^{27}\le X<1\,635\,876\,000$ |
| Upper center | $X^2\le Y<2\,676\,090\,287\,376\,000\,000$ |
| An occurrence attaining equality | $(r,s)=(3,16)$ for $p\in\{2,3,5\}$, or $(6,32)$ for $p=2$ |

Thus [`outside93`](Boundary93.lean) gives a **strict** increase above
$16/3$ when either of those upper bounds is reached.
[`window93`](Window93.lean) also proves the strict bound whenever
$Y^7\ge X^{15}$, with no additional absolute threshold on $Y$.
The finite interval
in this table concerns the equality case only. The argument does not
rule out larger increases, smaller $X$, or $Y<X^2$.

## 1. Polynomial interpolation at all three positions

The key step is an absolute height bound under the provisional assumption
$3s\le16r$ everywhere. Unlike a correction based on an expansion for
$Y$ large compared with $X^2$, the following estimate includes $Y=X^2$.

Use [the integer polynomial $F$](Big93.lean) with 244 terms. Its
monomials $X^iY^j$ satisfy $i+2j\le52$. At each of the three centers
$(c,c)$ with $c=-1,0,1$, the coefficient of $u^iv^j$ in
$F(u+c,v+c)$ vanishes if $3i+16j<144$. Equivalently, the first
nine rows must begin with the following numbers of zero coefficients.

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum $i$ | 48 | 43 | 38 | 32 | 27 | 22 | 16 | 11 | 6 |

[makeBig93.py](makeBig93.py) finds the coefficients with exact linear
algebra. It starts with even total degree, $i+2j\le52$ and
$17i+90j\ge810$ at the origin. At $(1,1)$ it kills 243 coefficients
by a homogeneous linear system, with $(-1,-1)$ accounted for by parity.
The key numerical coincidence is that for $n=1,\ldots,9$,

$$
\left\lceil\frac{90n}{17}\right\rceil
=\left\lceil\frac{16n}{3}\right\rceil.
$$

This permits the stronger slope $16/3$. The proof does not assume the
rank of the matrix. [Taylor93](Taylor93.lean) proves that Horner
translation gives the correct polynomial and that the zero rows imply
the required divisibility. [Local93](Local93.lean) checks the explicit
tree against $F$ by definitional equality and checks all three
translations with `decide +kernel`.

Indeed, at $u=x+i$ and $v=y+i$, the valuation bound implies
$v^n\mid u^{\lceil16n/3\rceil}$ for each $n$. Applying this with
$n=9-j$ shows that $v^9$ divides every surviving monomial of the
translated polynomial. Hence each $(y+i)^9$ divides $F(X,Y)$.
The endpoints can share only a factor of two, so
[Join93](Join93.lean) gives

$$
P^9\mid 2^9 F(X,Y).
$$

### Size and sign at the square

[Size93](Size93.lean) proves for $X\ge2^{27}$ and $Y\ge X^2$

$$
0<F(X,Y)<2^{150}Y^{26}.
$$

Terms below weight 52 satisfy $X^iY^j\le 2^{-27}Y^{26}$. Negative
terms of weight 52 have $i\ge4$ and are bounded in magnitude, apart
from their coefficients, by $X^4Y^{24}$. The positive coefficient of
$X^4Y^{24}$ dominates their combined contribution. The positive
coefficient of $Y^{26}$ covers the terms of lower weight. The proof
adds the bounds in a binary tree and checks the final coefficients
with integer arithmetic.

Since $16Y^3\le17P$ for $Y\ge5$ and $17^9<2\cdot16^9$,
[Cap93](Cap93.lean) yields

$$
Y^{27}<2P^9\le 2^{10}F(X,Y)<2^{160}Y^{26}.
$$

Thus **$Y<2^{160}$**. [`height93`](Height93.lean) proves this
implication using only standard Lean axioms. The subsequent finite
sieves are needed to sharpen the conclusion.

## 2. Turning the height bound into a rise of at least 16/3

As in [Stage 91](../stage91/README_ETAPA91.md), set

$$
e_i=\frac{y+i}{\gcd(y+i,(x+i)^5)},\qquad
E=\operatorname{lcm}(e_0,e_1,e_2),\qquad C=7\,573\,500.
$$

At each prime $\nu_p(e_i)=\max(s-5r,0)$. These three factors are
pairwise coprime by [Product91](../stage91/Product91.lean), so
$E=e_0e_1e_2$. At every position $y+i\mid E(x+i)^5$.
The earlier height estimate gives $Y<CXE^3$ and therefore

$$
X<CE^3,\qquad Y<C^2E^6,\qquad y+2\le C^2 E^6.
$$

Suppose first that **all** ratios are strictly below $16/3$.
For $v=s-5r>0$, the strict inequality gives $r\ge3v+1$ and hence
$s\ge16v+5$. In particular $e_i^{16}\mid y+i$ and the new
height bound forces $e_i\le1024$.

By [`strict92`](../stage92/Strict92.lean) there is an occurrence with
$4s>21r$. Here $3v<r<4v$, which implies $v\ge2$.
Thus a prime square divides one of the $e_i$, so $E\ne6$.

### Two or more nontrivial excesses

If the ordered excesses are $a\ge b\ge c$ with $b\ge2$, then
$a>b>c$ by coprimality. For the two largest factors use

$$
M(t)=
\begin{cases}
t^{21}& t\in\{2,3,5,7,11,13\},\\
t^{18}& t\in\{4,9\},\\
t^{16}&\text{otherwise}.
\end{cases}
$$

The stronger moduli follow from $s\ge16v+5$. An upper entry
$M(a)k$ must lie at distance one or two from a multiple of $M(b)$.
Hence

$$
0<k\le\frac{C^2(ab(b-1))^6}{M(a)},\qquad
M(a)k\equiv\pm1,\pm2\pmod{M(b)}.
$$

[Pair93](Pair93.lean) excludes every coprime pair for $5\le a\le1024$.
For $a=4$ the only possibility is $(4,3,1)$. Now the upper entries
must be divisible by $2^{37}$ and $3^{21}$. The only size-compatible
representative for the second is $23\,687\,346\,207\,739\,346\,946$.
Its 3-adic valuation is 23, whereas $v=1$ requires $s\equiv1\bmod5$.
For $a=3$ we would have $E=6$.

### A single nontrivial excess

Write $e=E=e_i$ at that occurrence. Then $e^{16}\le C^2e^6$
implies $e\le23$. The square divisor leaves $4,8,9,12,16,18,20$.
[Four93](Four93.lean) removes $12,18,20$ by multiplying the powers
forced at their two primes and comparing with $C^2e^6$.
The remaining cases have $y+i=eB^5k$ as follows.

| $e$ | $B$ | $eB^5$ | Maximum $k$ |
|---:|---:|---:|---:|
| 4 | 128 | $2^{37}$ | 1,709,398 |
| 8 | 1,024 | $2^{53}$ | 1,669 |
| 9 | 2,187 | $3^{37}$ | 67 |
| 16 | 8,192 | $2^{69}$ | 1 |

Since $\gcd(y+i,(x+i)^5)=B^5k$, we have $x+i=Bm$ and $k\mid m^5$.
The cofactors $m,k$ have identical prime supports. If a prime of
$m$ were absent from $k$, it would have to divide $e$ by the original
match. Then the gcd would be divisible by $B^5p$, which is impossible.
[Solo93](Solo93.lean) enumerates the feasible $k$ and all $m$ with the
same support and $2^{27}\le Bm+1$, $Bm\le CE^3$. It excludes both signs
of $eB^5k\pm1\mid E(Bm\pm1)^5$. At least one neighbor is in the
triple, giving the contradiction.

## 3. Restricting equality at 16/3

Return to the weaker assumption $3s\le16r$ everywhere.
We still have $e_i^{16}\mid y+i$, although the five extra copies of
each prime need no longer occur. The ninth-power polynomial still
gives $Y<2^{160}$.

* [Max93](Max93.lean) uses $M(t)=t^{16}$ for both entries and
  excludes every pair with $a\ge18$ and $b\ge2$. A single
  nontrivial excess has $a\le23$ by the size argument.
* [Box93](Box93.lean) considers ordered triples $(u,v,w)$ of pairwise
  coprime excesses in $[1,23]$ with $E=uvw\ge7$. Each triple fixes
  $y$ modulo $E^{16}$ through $u^{16}\mid y$, $v^{16}\mid y+1$ and
  $w^{16}\mid y+2$. The computation verifies each proposed residue and
  the proof shows that the enumeration covers $2^{54}\le Y<C^2E^6$.
  At the position with largest excess $a$, set $B=a^3$ and
  $y+i=a^{16}k$. The cofactor argument applies again. The neighbor
  test uses the full $E$ at both signs. No candidate survives.
* The remaining bound $E\le6$ combines with $Y\ge2^{54}$ to give
  $E\ge3$. When $E=3$, one position carries $3^{16}$. The
  normalization of [Even91](../stage91/Even91.lean) and the
  residue argument modulo 9 in [Nine93](Nine93.lean) exclude it.
  The latter adapts [Nine92](../stage92/Nine92.lean) since $3^{16}$
  already ensures that both corresponding entries are divisible by 9.

This leaves $E\in\{4,5,6\}$. Now $X< C6^3$ and $Y<(C6^3)^2$.
By `rise93` at least one occurrence attains equality. It has
$(r,s)=(3t,16t)$, so $p^t\mid E$. The only possible $p^t$ are
$2,3,4,5$. [`equality93`](Boundary93.lean) verifies this restriction.
No existence claim is made for any of the remaining cases.

There is also a useful relative bound. Under the same cap on the
multiplicities we have $Y<C6^3 X$ from [Height91](../stage91/Height91.lean).
As $(C6^3)^7\le (2^{27})^8\le X^8$, this implies $Y^7<X^{15}$.
Consequently any match with $Y^7\ge X^{15}$ must strictly exceed $16/3$.

## Reproduction and trust

Use Python 3.10 or later on Linux, Lean and `leanc` 4.24.0, with
Mathlib v4.24.0 and its dependencies on `LEAN_PATH`.
From the repository root run

```bash
python3 -B stage93/verify93.py
```

[verify93.py](verify93.py) collects the transitive imports, compiles in
a temporary directory, checks the public statements and reports their
axioms. It uses C generated by Lean from [Grid92](../stage92/Grid92.lean)
to accelerate some finite checks. No external search output is an input
to a Lean proof.

The [core log](verification.log) records a clean build with `--core`,
including the 39 earlier dependencies. The [extended build](audit93.log)
uses `--prebuilt --through-boundary` with the earlier stages on `LEAN_PATH`
and recompiles 15 Stage 93 modules through the equality case.
Window93 was then checked separately. The [final audit](final93.log)
uses `--audit-only` on all 16 compiled modules. Of 24 public
theorems, 11 rely on `Lean.ofReduceBool` and `Lean.trustCompiler`.
In this stage the four `native_decide` checks are in Pair93, Solo93,
Max93 and Box93. The result `rise93` also uses the finite checks behind
`strict92`. The polynomial identities, translation checks and
`height93` use only `propext`, `Classical.choice` and `Quot.sound`.

The two optional generators [makeBig93.py](makeBig93.py) and
[makeLocal93.py](makeLocal93.py) reproduce Big93, Size93 and Local93.
Run them in that order in a scratch directory with SymPy 1.14.0.
The two scripts generate Lean source, and the proof is checked
independently of SymPy.

### Independent exact arithmetic

| Program | Count | Output |
|---|---:|---|
| [check_pair93.py](check_pair93.py) | 1,271,752 signed congruences, plus the exceptional pair | [pair93.log](pair93.log) |
| [check_solo93.py](check_solo93.py) | 4,735,484 cofactor pairs, 9,470,968 neighbor tests | [solo93.log](solo93.log) |
| [check_max93.py](check_max93.py) | 1,271,444 signed congruences | [check_max93.log](check_max93.log) |
| [check_boundary93.py](check_boundary93.py) | 887,951 indexed centers, 13,229,997 cofactor pairs, 26,459,994 neighbor tests | [boundary93.log](boundary93.log) |

Each script uses only the Python standard library. Run with assertions
enabled. The counts apply to the different restrictions in each check.
A center can be counted under more than one ordered triple.

```bash
cd stage93
python3 -B check_pair93.py
python3 -B check_solo93.py
python3 -B check_max93.py
python3 -B check_boundary93.py
```

