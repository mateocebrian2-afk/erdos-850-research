# Stage 91 — A multiplicity increase of at least 21/4 above the square

This is a **partial result** on Erdős #850. A match means that $0<x<y$ are
integers and that $x+i$ and $y+i$ have the same prime divisors at each
$i\in\{0,1,2\}$. Write $X=x+1$, $Y=y+1$, $P=y(y+1)(y+2)$.

## Result and scope

If a match satisfies $X\ge 2^{27}$ and $Y\ge X^2$, some index $i$ and
prime $p\mid x+i$ satisfy

$$
4\nu_p(y+i)\ \ge\ 21\nu_p(x+i).
$$

The formal statement is [`Stage91.quarter91`](Quarter91.lean). It allows
equality, places no upper bound on $Y$, and has no hypothesis on the number
of primes. Two finite checks use Lean's `native_decide`, the CRT table in
[TightCRT91](TightCRT91.lean) and the odd-cofactor table in
[Last91](Last91.lean). This adds `Lean.ofReduceBool` and
`Lean.trustCompiler` to the axiom report of the final result. There is also
a proof [`Stage91.improved91`](Bound91.lean) with only the standard axioms
that gives the strict inequality $34\nu_p(y+i)>177\nu_p(x+i)$.

The result excludes the entire range in which every increase is strictly
below $21/4$ under these height hypotheses. A prime may still attain or
exceed this factor. No finite search for small $x$ is assumed, and the
argument does not settle the range $Y<X^2$.

## 1. Excess above five and the improved height bound

Let $r=\nu_p(x+i)$ and $s=\nu_p(y+i)$ at one position. Put

$$
e_i=\frac{y+i}{\gcd(y+i,(x+i)^5)},\qquad
E=\operatorname{lcm}(e_0,e_1,e_2).
$$

Then $\nu_p(e_i)=(s-5r)_+$ and $y+i\mid E(x+i)^5$.
The $e_i$ are pairwise coprime. Only 2 could divide both endpoints,
and a positive excess at 2 in a match would require $2^6\mid y+i$.
Thus $E=e_0e_1e_2$ by [Product91](Product91.lean).

For $C=7\,573\,500$ the new [height estimates](Height91.lean) are

$$
Y\le X^2\ \Longrightarrow\ P^3<CX^{17}E^3,\qquad
Y\ge X^2\ \Longrightarrow\ Y<CXE^3.
$$

This halves the constant in [stage 90](../stage90/README_ETAPA90.md).
The [parity argument](Even91.lean) gives $P^3\mid4E^3F(X,Y)$ for the
[stage 90 polynomial](../stage90/GrowthForm90.lean). Odd endpoints
have no common factor. For even endpoints the expansions at both
endpoints give an extra factor of two after division by the corresponding
cube. The central entry is then odd. Both height bounds follow from the
previous sign and size estimates.

Above the square, $X^2\le Y<CXE^3$ implies

$$
X<CE^3,\qquad y+2\le C^2 E^6.
$$

## 2. Why strict inequality makes the sieve finite

Suppose $4s<21r$ at every prime in the common support. For
$c=\nu_p(e_i)>0$ we have $s=5r+c$ and $4c<r$, so
$r\ge4c+1$ and $s\ge21c+5$. Hence

$$
M(e_i)\mid y+i,\qquad M(a)=a^{21}\operatorname{rad}(a)^5.
$$

Here $\operatorname{rad}(a)$ is the product of the distinct primes
dividing $a$, with $\operatorname{rad}(1)=1$. The formal proof in
[Rad91](Rad91.lean) multiplies the extra prime powers only after
removing the common factor $e_i^{21}$.

Sort the excesses as $a\ge b\ge c$. If $a>1$, then

$$
a^{21}\operatorname{rad}(a)^5\le C^2(abc)^6\le C^2 a^{18},
\qquad 32a^3\le C^2.
$$

We use the slightly relaxed bound $a\le12\,148$.
If $b>1$, coprimality implies $a>b>c\ge1$. The entries carrying the two
largest factors differ by $d=1$ or $2$. If the earlier one is $z$ and the
later one is $z+d$, put $U,V=M(a),M(b)$ in their order of appearance.
The later entry must satisfy

$$
z+d\equiv d\pmod U,\qquad z+d\equiv0\pmod V,\qquad
z+d\le L=C^2(ab(b-1))^6 .
$$

[TightCRT91](TightCRT91.lean) checks both orders and both distances.
After testing the size of each modulus and coprimality, **584 pairs**
remain. In all **2,336** cases the least nonnegative representative
exceeds $L$. Lean checks the residues and their bounds explicitly.
This proves $b=c=1$. The ordering and passage back to the original
positions are in [Join91](Join91.lean).

## 3. The last two possibilities

With only one nontrivial excess, $E=a$. By $Y\ge2^{54}$ and the
height bound,

$$
2^{54}<C^2a^6,\qquad a^{15}\operatorname{rad}(a)^5\le C^2 .
$$

[One91](One91.lean) reduces this to $a=3$ or $a=4$.

* **$E=3$.** The entry carrying the excess is divisible by $3^{26}$.
  The positive integer $4E^3F/P^3$ is less than two since
  $Y\ge X^2$ and $X\ge2^{27}$. It must equal one.
  At that entry write $k=3(x+i)^5/(y+i)$. Reducing the resulting
  identity modulo 9 gives $8(-748)k^3-16\equiv0$ at either endpoint
  or $8(1020)k^3+2\equiv0$ at the center. Neither is possible.
  See [Even91](Even91.lean) and [Nine91](Nine91.lean).
* **$E=4$.** The corresponding entry is divisible by $2^{47}$.
  Write $y+i=2^{47}k$, $x+i=512m$. The common support and exact
  excess imply that every prime of $m$ divides $k$. The bounds give
  $128\le k\le1669$ and $262144\le m\le946688$.
  One adjacent entry must satisfy $2^{47}k\pm1\mid4(512m\pm1)^5$
  with matching signs. [Last91](Last91.lean) and [Power91](Power91.lean)
  rule this out. If $2^{52}\nmid y+i$, the exact valuation forces $k$ odd.
  An independent check that allows both parities tests **41,068** pairs
  $(k,m)$ and rejects both signs for each.

This proves the claimed non-strict bound. If $4s=21r$ is allowed,
$r=4c$ and $s=21c$ become possible. The extra factor $p^5$ in
$M(e_i)$ can then disappear. Using the same CRT table in that case would
be invalid.

## 4. Other results and the proof with standard axioms

The proof of the strict bound $177/34$ is independent of the larger CRT
table. In particular it remains checkable without trusting compiled
evaluation.

1. Assume $5s\le26r$. Then $e_i^{26}\mid y+i$, and the original
   constant $C_0=15\,147\,000$ already gives $e_i\le62$.
   [Wide91](Wide91.lean) and [Slope91](Slope91.lean) leave
   $E\in\{3,4,5,6\}$. The case 3 is as above. Cases 4 and 5 use the
   smaller cofactor tests of [Power91](Power91.lean). Case 6 forces
   $y+2=7\,901\,862\,714\,404\,765\,696$ by CRT. The three primes
   $5,21661,48731$ would then force $5\,277\,810\,955\mid X$,
   contradicting $X^2\le Y$ by [SixTotal91](SixTotal91.lean).
   Hence [Best91](Best91.lean) gives $5s>26r$ somewhere.
2. If all increases satisfy $bs\le ar$ with $5b\le a$ and $17a\le90b$,
   [Convex91](Convex91.lean) gives $E^a\le P^{a-5b}$.
   [Bound91](Bound91.lean) deduces $Y^{90b-17a}< C^{2a}$.
   Taking $(a,b)=(177,34)$ gives $Y^{51}<C^{354}$.
   But $26r<5s$ and $34s\le177r$ imply $s\ge177$,
   forcing $Y+1\ge2^{177}$, a contradiction.

For arbitrary multiplicities put
$T=\prod_i (y+i)^b/\gcd((y+i)^b,(x+i)^a)$, with each gcd in the
corresponding factor. [Tail91](Tail91.lean) and [Cross91](Cross91.lean)
give, for $b>0$, $a\ge5b$,

$$
E^a\le P^{a-5b}T^5,\qquad
Y\le X^2\ \Longrightarrow\ P^{15b}<(C_0 X^{17})^aT^{15}.
$$

If $Y\ge X^2$ and $17a\le90b$ they also give
$X^{90b-17a}<C_0^a T^{15}$.
[Mass91](Mass91.lean) and [Saturation91](Saturation91.lean) retain
gcd information. For $G=\prod_i\gcd(x+i,y+i)$ and
$S=\gcd(E^k,y-x)$ with $k\ge\lfloor\log_2(y-x)\rfloor$, one has
$EGS^4\mid P$. Here $S$ is precisely the part of $y-x$ supported on
the primes of $E$.

The following separate estimates have **no minimum size for $X$**
beyond $x>0$. They apply to every match.

| Height hypothesis | Necessary increase |
|---|---|
| $Y^3\ge262144X^8$ | Some $s>6r$ |
| $Y\ge211X^3$ | Some $s>7r$ and another $s'>5r'$ at a distinct position and a distinct prime |

[Six91](Six91.lean) and [Seven91](Seven91.lean) use auxiliary polynomials
of degree two in $Y$. [Pair91](Pair91.lean) bounds the product of any
two excesses from below. [Peaks91](Peaks91.lean) combines the witnesses.

## 5. Reproduction

Use Lean 4.24.0 with Mathlib v4.24.0 and its dependencies on `LEAN_PATH`.
The scripts expect the sibling `stage90` directory from this repository.
They use temporary build directories.

```bash
bash stage91/verify91.sh
bash stage91/verifyQuarter91.sh
python3 -B stage91/check91.py
python3 -B stage91/quarter91.py
```

The first command checks the 22 modules of the standard-axiom proof
and audits 71 public theorems. The second runs the first and adds six
modules for the $21/4$ result. The extension can also be run with
`--prebuilt` if the dependencies have already been compiled and are
on `LEAN_PATH`. See [verification.log](verification.log) and
[quarter.log](quarter.log). The two Python programs are independent
integer checks and are never imported by Lean. Their outputs are
[checks.log](checks.log) and [quarter-checks.log](quarter-checks.log).

