# Stage 92 — Multiplicity bounds from the square to the cube

This is a partial result on Erdős #850. A **match** consists of positive
integers $x<y$ such that $x+i$ and $y+i$ have the same prime divisors for
each $i=0,1,2$. Write $X=x+1$, $Y=y+1$, $Z=y+2$ and $P=y(y+1)(y+2)$.
For a prime in the common support at position $i$, write
$r=\nu_p(x+i)$ and $s=\nu_p(y+i)$. Both are positive.

## Results

Assume $Y\ge X^2$.

* If $X\ge 2^{27}$, then **some occurrence has $19s>100r$**.
  [`strict92`](Strict92.lean) first rules out a maximum of exactly
  $21/4$, the endpoint left by [Stage 91](../stage91/README_ETAPA91.md).
  [`rise92`](Rise92.lean) then rules out the entire interval up to and
  including $100/19$. There is no upper bound on $Y$ in the hypotheses.
* If $P$ has at least 28 distinct prime factors, then **some occurrence
  has $17s\ge90r$**, without a minimum size for $X$ beyond $x>0$.
  The proof of [`many92`](Many92.lean) uses only standard Lean axioms.
  It also gives information in the equality case.
* If $X\ge4$, $Y^{10}\ge X^{27}$ and $Y\ge 2^{72}$,
  then **some occurrence has $17s>90r$**, regardless of the
  number of primes. See [`transition92`](Transition92.lean).
* If $Y\ge X^3$ and $Y\ge 2^{81}$, then **some occurrence has
  $13s>72r$** by [`jump92`](Jump92.lean). Both this theorem and
  the preceding one use only standard Lean axioms.

For $X\ge2^{27}$ the two lower bounds on $Y$ follow automatically
from the corresponding relative height conditions.

These are necessary conditions. They allow smaller increases at other
occurrences. They do not exclude matches with larger increases or treat
the range $Y<X^2$.

## Common estimates

Use the positive integers

$$
e_i=\frac{y+i}{\gcd(y+i,(x+i)^5)},\qquad
E=\operatorname{lcm}(e_0,e_1,e_2),\qquad C=7\,573\,500.
$$

We have $\nu_p(e_i)=\max(s-5r,0)$ and $y+i\mid E(x+i)^5$.
The $e_i$ are pairwise coprime. Only 2 could divide both endpoint
factors. In that case $x$ is even by the support condition, and both
upper endpoints would be divisible by $2^6$, despite their difference
of two. Thus $E=e_0e_1e_2$ by [Product91](../stage91/Product91.lean).

The estimate $Y<CXE^3$ from [Height91](../stage91/Height91.lean)
and $X^2\le Y$ imply

$$
X<CE^3,\qquad Y<C^2 E^6,\qquad Z\le C^2 E^6.
$$

In particular each $x+i$ is at most $CE^3$.

## 1. Removing equality at 21/4

Assume $X\ge2^{27}$ and $4s\le21r$ everywhere. Since
$21(s-5r)\le s$, **$e_i^{21}\mid y+i$** at each position, including
the case of equality. [Reduce92](Reduce92.lean) uses this divisibility
to separate the following cases.

### Total excess six

If $E=6$, there are indices $i,j$ with $2^{21}\mid y+i$ and
$3^{21}\mid y+j$. They may coincide. For $T=y+j$, the conditions

$$
T\equiv j-i\pmod{2^{21}},\qquad T\equiv0\pmod{3^{21}},
\qquad 2^{54}-1\le T\le C^2 6^6
$$

give 606 candidates over the five differences $j-i$. For each one,
[Six92](Six92.lean) considers $2^{27}-1\le x+j\le C6^3$ with the
prime support of $T$. At least one neighbor is in the triple. Neither
sign satisfies $T\pm1\mid 6(x+j\pm1)^5$ in any candidate pair.

### At least two factors greater than one

Order the three factors as $a\ge b\ge c$. If $b\ge2$, coprimality
gives $a>b>c$. We get

$$
a^{21}\le Z\le C^2(abc)^6\le C^2 a^{18},
\qquad a\le38\,565.
$$

The case $a=3$ gives $E=6$. For $a\ge4$ put $c_{\max}=b-1$,
except that $c_{\max}=1$ for $(a,b)=(4,3)$ by coprimality.
Write the entry divisible by $a^{21}$ as $a^{21}k$. The other entry,
divisible by $b^{21}$, is at distance one or two. Thus

$$
0<k\le\left\lfloor\frac{C^2(ab c_{\max})^6}{a^{21}}\right\rfloor,
\qquad a^{21}k\equiv\pm1,\pm2\pmod{b^{21}}.
$$

[Grid92](Grid92.lean) first tries the modulus $b^2$ with the weaker
bound $\lfloor C^2/a^3\rfloor$. It falls back to $b^{21}$ and the
displayed bound. For modulus $q$ and upper bound $L$, it checks that
$h$ is an inverse of $a^{21}$ modulo $q$ and that the least residues
of both $h$ and $2h$ lie strictly between $L$ and $q-L$. This excludes
both signs. [Residues92](Residues92.lean) and [Cert92](Cert92.lean)
prove the implication and justify skipping an initial interval when
the size inequality already fails. [Table92](Table92.lean) checks
the finite table.

### Only one factor greater than one

Write $e=E=e_i$. The inequalities $2^{54}\le Y<C^2e^6$ and
$e^{21}\le Z\le C^2e^6$ force $3\le e\le8$ and also exclude $E=1$.

For $e=3$ the normalized identity from [Even91](../stage91/Even91.lean)
is $2P^3=8\cdot3^3 F(X,Y)$ with the
[Stage 90 polynomial](../stage90/GrowthForm90.lean).
Both $x+i$ and $y+i$ are multiples of 9, since
$3^{21}\mid y+i\mid3(x+i)^5$. Set $t=3(x+i)^5/(y+i)$.
Expanding at the chosen position, dividing by $(y+i)^3$ and reducing
modulo 9 gives $8(-748)t^3-16\equiv0$ at an endpoint or
$8(1020)t^3+2\equiv0$ at the center. Neither is possible.
[Nine92](Nine92.lean) checks all three expansions.

For $4\le e\le8$ put $y+i=e^{21}k$. Then $e^{20}k\mid(x+i)^5$,
so $x+i=e^4m$ and $k\mid m^5$. Conversely, if $p\mid m$ and
$p\nmid k$, then $p$ must divide $e$ by the support condition.
Writing $v=\nu_p(e)>0$ gives
$\nu_p(e_i)=\max(v-5\nu_p(m),0)<v$, a contradiction.
Hence $k$ and $m$ have the same prime support. The bounds become

$$
em\le C,\quad e^{15}k\le C^2,\quad e^4m+1\ge2^{27},\quad
e^{21}k+1\ge2^{54}.
$$

[Solo92](Solo92.lean) enumerates $m$ as the product of the distinct
prime factors of $k$ times an integer supported on those primes.
For every candidate both divisibilities
$e^{21}k\pm1\mid e(e^4m\pm1)^5$ fail. This completes the proof that
some occurrence satisfies $4s>21r$.

## 2. Going from a strict 21/4 to a strict 100/19

Suppose now that $19s\le100r$ everywhere. At the occurrence just
proved to exist, the integrality of $r,s$ gives

$$
400s\ge2100r+100\ge399s+100.
$$

Thus $s\ge100$, and $p^{100}\mid y+i$. The small difference between
the two rational thresholds forces a large prime power at one position.

We also have $e_j^{20}\mid y+j$ for every $j$ because
$20(s-5r)\le s$. Hence $E^{20}\le P<Y^3$. Raising $Y<C^2E^6$ to
the tenth power gives $Y^{10}<C^{20}Y^9$ and so $Z\le C^{20}$.
It follows that $p\le23$ since $24^{100}>C^{20}$.

Set $a=e_i$ at that occurrence. Let $b=e_j$ be the larger of the two
remaining factors. The choice of $i$ imposes no ordering on $a,b$.
[Bridge92](Bridge92.lean) gives

$$
1\le b\le C,\qquad Z\le C^2a^6 b^{12},\qquad a^{20}\le Z,
\qquad Z^7\le C^{20}b^{120}.
$$

Indeed the tenth power of the second inequality absorbs $a^{60}$
into $Z^3$. Writing $y+j=b^{20}k$ now gives

$$
k^7 b^{20}\le C^{20},\qquad
k\le(\lfloor C/b\rfloor+1)^3,\qquad
b^{20}k\equiv\pm1,\pm2\pmod{p^{100}}.
$$

The second bound uses $C/b\ge1$ and $20/7<3$.
For $b=1$ the bound on $Z^7$ contradicts $2^{700}>C^{20}$.
For $p\mid b$, the gap would be divisible by $p^{20}$.
[ReachGrid92](ReachGrid92.lean) checks the other pairs with a smaller
power of $p$ first, then the full $p^{100}$ if needed.
[Reach92](Reach92.lean) proves that a successful check excludes the
pair. [ReachTable92](ReachTable92.lean) covers the nine primes and
all $1\le b\le C$. This proves $19s>100r$ somewhere.

## 3. What happens at 90/17

This argument is independent of the two preceding sieves. Only $x>0$,
$x<y$, the support condition and $Y\ge X^2$ are needed initially.
If $17s\le90r$ everywhere, define

$$
k_i=(y+i)/e_i^{18},\qquad K=k_0 k_1 k_2=P/E^{18}.
$$

For $p\mid y+i$ we have

$$
\nu_p(k_i)=s-18\max(s-5r,0)
=\min(s,90r-17s).
$$

Thus the $k_i$ are integers, and $p\mid k_i$ holds exactly when
$17s<90r$. The key point is that the height estimate cancels all
powers of $E$ in the bound for $K$,

$$
0<K=\frac{P}{E^{18}}<\frac{Y^3}{E^{18}}<C^6.
$$

[Barrier92](Barrier92.lean) formalizes this argument. The product
of the first 28 primes, through 107, exceeds $C^6$.
[Count92](Count92.lean) verifies this in the kernel and proves that
any 28 distinct primes have at least that product.

It follows that at most 27 distinct primes divide $K$. Every prime
of $P$ outside that set has $17s=90r$ at **each** occurrence, so
$(r,s)=(17t,90t)$ for some positive integer $t$ that may depend on the
occurrence. This is [`rigidity92`](Many92.lean). If $P$ has at least
28 distinct primes, strict inequality $17s<90r$ everywhere is
impossible. The argument still allows equality.

## 4. Using the integer quotient and the central gcd

Here $G=\gcd(X,Y)$ and $F$ denotes the polynomial from Stage 90.
[Even91](../stage91/Even91.lean) and [Integer92](Integer92.lean)
supply a positive integer

$$
D=\frac{4E^3F(X,Y)}{P^3},\qquad DY<CXE^3.
$$

The leading two terms in $Y$ that involve $X$ are
$1893375XY^8-2065500X^2Y^7$. The ratio of their coefficients in
absolute value is $12/11$. Multiplication by $11Y+12X$ therefore
cancels the term in $X^2Y^8$. Define

$$
d=11\cdot1893375XP^3-(11Y+12X)F,\qquad
L=11CXE^3-D(11Y+12X)=\frac{4E^3d}{P^3}.
$$

In particular $G\mid L$. The sign of $d$ is essential for using $G\le L$.

* For $X\ge2$ and $Y\ge X^3$, [Gap92](Gap92.lean) proves $0<Xd<6F$.
  Both differences are expanded in powers of $Y-X^3$. Their
  coefficients have nonnegative decompositions using $X-2$.
* For $X\ge4$ and $Y\ge X^2$, [UniformGap92](UniformGap92.lean) proves
  $0<XY^3d<(8Y^3+4X^9)F$. For the lower bound it separates off

$$
Y^5\left(46250X^3(20Y-9X^3)^2+1250000Y(2Y-X^3)^2\right).
$$

For the upper bound it separates $7000000XY^9(Y-X^3)^2$ from
$(8Y^3+4X^9)F-XY^3d$. In both cases the remaining polynomial is
positive by expansion in $Y-X^2$ with coefficients expressed using
$X\ge4$. The Lean files give the full decompositions and check the
polynomial identities.

Since $L/D=d/F$, the first bound gives $XG\le XL<6D$.
Multiplying by $Y$ and using $DY<CXE^3$ proves the first inequality
below. The second follows the same way using $XY^3G$.

| Range | Necessary bound |
|---|---|
| $X\ge2,\ Y\ge X^3$ | $YG<45\,441\,000E^3$ by [Cubic92](Cubic92.lean) |
| $X\ge4,\ Y\ge X^2$ | $Y^4G<C(8Y^3+4X^9)E^3$ by [Uniform92](Uniform92.lean) |

Both bounds require only the parity implication $2\mid y\Rightarrow2\mid x$
in addition to the stated size conditions and $0<x<y$.

### Applying an upper bound on all multiplicities

Suppose $bs\le ar$ everywhere, with $b>0$ and $a\ge5b$. At the
center we have $bs\le a\min(r,s)$, hence $Y^b\mid G^a$.
Also $a\max(s-5r,0)\le(a-5b)s$ at each position. Thus

$$
Y^b\le G^a,\qquad E^a\le P^{a-5b}\le Y^{3(a-5b)}.
$$

By [Center92](Center92.lean), whenever $YG<AE^3$ and $8a\le46b$,
we obtain the useful bound

$$
Y^{46b-8a}<A^a.
$$

### Strictly above 90/17 from the height condition alone

Suppose $X\ge4$, $Y^{10}\ge X^{27}$ and $Y\ge2^{72}$. These
conditions imply $Y\ge X^2$. If every ratio were at most $90/17$,
then $G^{90}\ge Y^{17}$ and $E^{90}\le Y^{15}$.
Set $M=\max(8Y^3,X^9)$. Both terms have cube at most $Y^{10}$.
Thus $8Y^3+4X^9\le5M$ and the uniform bound yields

$$
Y^{377}\le (Y^4G)^{90} < (5C)^{90}Y^{300}Y^{45}.
$$

This contradicts $Y^{32}\ge (2^{72})^{32}>(5C)^{90}$.
[Transition92](Transition92.lean) proves this independently of the
support count and the finite sieves.

### Strictly above 72/13 at the cube

Let $Y\ge X^3$, $Y\ge2^{81}$ and $A=45\,441\,000$.
[Jump92](Jump92.lean) first proves that some ratio exceeds $83/15$.
Otherwise $Y^{26}<A^{83}$ would give $Y<2^{82}$. Any occurrence
with $94r<17s$ would then satisfy $s\ge83$, since
$83(17s-94r)+94(83r-15s)=s$. This is too large for $y+i\le2^{82}$.
Applying the bound again with $94/17$ gives $Y^{30}<A^{94}$,
contradicting $Y\ge2^{81}$.

Now assume every ratio is at most $72/13$. Then $Y^{22}<A^{72}$,
so $Y<2^{84}$. At a position with $83r<15s$ we have

$$
83r<15s,\qquad 13s\le72r,\qquad s\le84.
$$

These force $(r,s)=(13,72)$ and $p=2$. In fact $13\le r\le15$,
and only $r=13$ admits an integer $s$ in the interval.
At every position $e_j^{72}\mid(y+j)^7$, so $e_j\le288$.
At the distinguished position $\nu_2(e_i)=7$, hence $e_i=128$
because $256$ has valuation 8 and the next multiple of 128 is too large.
Also $G^{72}\ge Y^{13}$ gives $G\ge25\,000$. We conclude

$$
2^{81}\cdot25\,000\le YG < A E^3\le A(128\cdot288^2)^3
<2^{81}\cdot25\,000.
$$

This contradiction uses only integer inequalities and standard Lean axioms.

## Reproduction and trust

Use Linux with Lean and `leanc` 4.24.0, Mathlib v4.24.0 and its
dependencies on `LEAN_PATH`, and Python 3. From the repository root run

```bash
bash stage92/verifyMany92.sh
```

This rebuilds the required Stage 90 and 91 modules, the 14 core modules
and the 11 additional modules in temporary directories. The scripts
check the exact statements and audit all 29 public theorems with
`#print axioms`. [verify92.sh](verify92.sh) also runs the core alone.
The [extended script](verifyMany92.sh) accepts `--prebuilt` to recheck
all 11 additional modules against prebuilt Stage 90 and 91 dependencies.
See [verification.log](verification.log) and [many.log](many.log).

Four finite checks use `native_decide` in Table92, ReachTable92,
Six92 and Solo92. The scripts compile the two large tables using shared
libraries built from Lean-generated C. Seven of the 29 public theorems,
including `strict92` and `rise92`, depend on `Lean.ofReduceBool` and
`Lean.trustCompiler`. The 14 theorems in the additional modules,
including `many92`, `transition92` and `jump92`, use only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

### Independent arithmetic checks

These programs repeat the finite searches separately. Lean does not
read their results. The C++ programs use exact GMP arithmetic with the
full moduli. The second program checks a universal upper bound on $k$
first. All signed residues exceed it, so no additional seventh-power
comparison is required.

| Check | Search size | Survivors | Output |
|---|---:|---:|---|
| [Two factors](check_pairs92.cpp) | 50,219,524 coprime pairs after size testing, 200,878,096 orientations and gaps | 0 | [pairs92.log](pairs92.log) |
| [Total six](check_six92.py) | 30,620 pairs, 61,240 neighbor tests | 0 | [six92.log](six92.log) |
| [One factor](check_solo92.py) | 340,941 pairs, 681,882 neighbor tests | 0 | [solo92.log](solo92.log) |
| [Power 100](check_reach92.cpp) | 56,809,150 pairs after exclusions, 227,236,600 signed residues | 0 | [reach92.log](reach92.log) |

On 64-bit Linux with GMP development headers and a C++17 compiler, run

```bash
cd stage92
python3 -B check_solo92.py
python3 -B check_six92.py
g++ -O3 -std=c++17 -pthread check_pairs92.cpp -lgmpxx -lgmp -o check_pairs92
./check_pairs92
g++ -O3 -std=c++17 -pthread check_reach92.cpp -lgmpxx -lgmp -o check_reach92
./check_reach92
```

