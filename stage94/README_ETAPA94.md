# Stage 94 — Two strict increases and two decreases in complementary height ranges

This is a partial result on Erdős problem 850. Let $0<x<y$ be integers.
Assume that $x+i$ and $y+i$ have the same prime divisors for each
$i=0,1,2$ separately. Write $X=x+1$, $Y=y+1$. At an occurrence $(i,p)$
in this common support, put $r=\nu_p(x+i)$ and $s=\nu_p(y+i)$.
Both exponents are positive.

## Results

| Hypotheses in addition to the match | Necessary conclusion | Lean theorem |
|---|---|---|
| $X\ge2^{27}$ and $Y\ge X^2$ | One occurrence with $3s>16r$ and a second with $3s>10r$, at different positions and different primes | [simultaneous94](Strict94.lean) |
| $x\ge2^{25}$ and $Y\ge X^2$ | Two different positions and primes with $3s>10r$ | [twoHigh94](PairHigh94.lean) |
| $x\ge320$ and $Y^3\ge320X^5$ | Two different positions and primes with $s>3r$ | [twoRises94](PairRise94.lean) |
| $Y\le X^2$ | Two different positions and primes with $s<r$ | [twoDrops94](Drops94.lean) |
| $x\ge320$, $Y^3\ge320X^5$ and $Y\le X^2$ | At a single position some prime has $s>3r$ and a different prime has $s<r$ | [mixed94](Drops94.lean) |
| No additional hypotheses | $Y\ne X^2$ | [notSquare94](Drops94.lean) |

No limit is placed on the number of primes. The last five rows have proofs with
only the standard Lean axioms. The first uses three new finite checks and the
results of [Stage 93](../stage93/README_ETAPA93.md).

## 1. Closing equality on the large side of the square

As in Stages 90–93, let

$$
 e_i=\frac{y+i}{\gcd(y+i,(x+i)^5)},\qquad E=\operatorname{lcm}(e_0,e_1,e_2),
 \qquad C=7\,573\,500.
$$

Suppose $X\ge2^{27}$ and $Y\ge X^2$. If every occurrence satisfies
$3s\le16r$, [residual93](../stage93/Boundary93.lean) gives $E\in\{4,5,6\}$.
Also $e_i^{16}\mid y+i$ and the $e_i$ are pairwise coprime. For the
[Stage 90 polynomial](../stage90/GrowthForm90.lean) $F$, the [parity
argument](../stage91/Even91.lean) and size bound give a positive integer

$$
 Q=\frac{4E^3F(X,Y)}{(Y^3-Y)^3},\qquad QY<CE^3X.
$$

In particular $X<CE^3$, $Y<C^2E^6$. At an entry with $e=e_i$ write
$B=e^3$, $y+i=e^{16}k$, $x+i=Bm$. The [cofactor lemma](../stage93/Solo93.lean)
gives $k\mid m^5$ and every prime of $m$ divides $k$, so their prime supports
are equal. At least one neighbor is in the triple. Its divisibility condition is

$$
 e^{16}k\pm1\mid E(Bm\pm1)^5
$$

with the same sign on both sides. The computed tests reject both signs.
The checks may include extra candidates. All necessary inclusions are proved in Lean.

### Excess four

One site has $e_i=4$. Thus $2^{32}\mid y+i$ and $4\mid x+i$.
Since $1\le Q\le3$, parity at this site gives $Q=2$.
[LocalEven94](LocalEven94.lean) shows that the entry divisible by 3
cannot be central. At the endpoint $j$ orient the variables with sign
$+1$ on the left and $-1$ on the right, and write $u=\pm(x+j)=3a$,
$v=\pm(y+j)$ and $k'=4u^5/v$. The normalized identity gives

$$
 16\equiv 4\big((k')^3(3a-1)+12(k')^2\big)\pmod9 .
$$

This forces $3\mid a$ and $3\nmid k'$, hence $3^{10}\mid y+j$.
The upper cofactor at site $i$ satisfies
$k\equiv18268(i-j)\pmod{59049}$. [Even94](Even94.lean)
checks all nine orders and indices $0,\ldots,926$ in each progression.

### Excess five

One site has $e_i=5$, so $B=125$ and the cofactor test needs
$118060\le k\le5873449$ and $1073742\le m\le7573500$.
[Trial94](Trial94.lean) runs bounded trial division and enumerates possible
$m$ starting at the product of the distinct primes of $k$. It returns
failure if either recursion runs out of steps. [TrialSound94](TrialSound94.lean)
proves that a successful check is sufficient. [FastTable94](FastTable94.lean)
computes the table, and [Five94](Five94.lean) applies it.

Without assuming a cap on all increases, [fiveRise94](FiveRise94.lean) also
shows that $E=5$ forces $(r,s)=(1,6)$ or $(2,11)$ at the prime 5.

### Excess six

The height bound gives $1\le Q\le12$. Take sites $i,j$ whose excesses
are divisible by 2 and 3, respectively. Then $2^{16}\mid y+i$,
$8\mid x+i$, $3^{16}\mid y+j$, $9\mid x+j$.
[PlaceSix94](PlaceSix94.lean) uses the local quotient $k'=6u^5/v$ at each site.
Changing both signs takes the right endpoint to the left expansion.

* At the site for 2, the center would give $16\mid Q$. At an endpoint
  even $k'$ would imply $128\mid8Q$, while odd $k'$ implies
  $32\mid 8Q+16$. Thus $i=0$ or $2$ and $Q\in\{2,6,10\}$.
* At the site for 3, an endpoint would give $9\mid 8Q+4(k')^3$,
  impossible for those three values. The center gives $3\mid Q$.
  Hence $j=1$ and $Q=6$.

It follows that $Y<(36C)^2=74\,335\,841\,316\,000\,000$ and $e_1=3$.
For $Y=3^{16}k$ the congruence $Y\equiv\pm1\pmod{2^{16}}$ gives
$k\equiv47297$ or $18239\pmod{65536}$. [SixTable94](SixTable94.lean)
checks indices $0,\ldots,26349$ in both progressions.
[Six94](Six94.lean) proves coverage and rules out the case.

All three exclusions are **under the cap**. They give [strict94](Strict94.lean).
They do not eliminate these values of $E$ when larger increases are allowed.

## 2. Why a second rise is forced

Discard any one position. Call the two remaining lower entries $a,a+h$
and the upper entries $b,b+h$, with $h=1$ or $2$.

For $a\ge2^{25}$, $b\ge a^2$, [pairHigh94](PairHigh94.lean) rules out
$b^3\mid a^{10}$ and $(b+h)^3\mid(a+h)^{10}$ simultaneously. The
auxiliary form $G$ given there satisfies $G(a+h,b+h,-h)=G(a,b,h)$.
Its local decomposition is

$$
 G=5a^{14}+a^{10}bA+a^7b^2B+a^4b^3C'+b^4D.
$$

The first divisibility implies $b^4\mid G$. The other gives
$(b+h)^4\mid G$ by symmetry. As $\gcd(b,b+h)\mid h$, this would imply
$b^4(b+h)^4\mid h^4G$, contradicting $0<h^4G<b^8$.
This applies to either remaining pair after choosing the first high rise.
A prime with $3s>10r$ has $s\ge4$, so it cannot occur with this property
at two positions at distance at most two.

There is also a lower threshold. [PairRise94](PairRise94.lean) uses

$$
 J=6a^5b-a^6+15a^4bh+20a^3bh^2-15a^2b^2h^2+
 18ab^3h^2+12ab^2h^3+9b^3h^3+8b^2h^4.
$$

For $72\le a\le b$ and $e>0$ with $b\mid ea^3$ and
$b+h\mid e(a+h)^3$, the symmetry and size estimates imply

$$
 b^3<h^2e^2(7a^5+73ab^2).
$$

For $e=1$ this is impossible if $a\ge320$ and $b^3\ge320a^5$.
The bound at $X,Y$ transfers to either choice of starting position
since $(y+i)/(x+i)$ increases as $i$ decreases. In particular at
$i=0$ the ratio $y^3/x^5$ is larger than $Y^3/X^5$.
Thus every pair contains a rise $s>3r$ in the stated region.

## 3. Two decreases and a common position

Let $D=y-x$. If there is no decrease at a position, then
$x+i\mid y+i$, equivalently $x+i\mid D$.
Assume $Y\le X^2$, so $D\le x(x+1)$. [Drops94](Drops94.lean)
checks each possible pair of positions without a decrease.

* For $1,2$ coprimality gives $(x+1)(x+2)\mid D$, which is too large.
* For $0,2$ one has $x(x+2)\mid 2D<2x(x+2)$, hence $2D=x(x+2)$.
  A prime of $x+1$ divides $D$ and neither endpoint, a contradiction.
* For $0,1$ one must have $D=x(x+1)$ and $y=x(x+2)$.
  Every prime of $y+2$ divides $x+2$ and therefore divides 2.
  This makes $x$ even, so $4\mid y$ and $y+2>2$ has an odd prime factor.

In particular the square itself is impossible. A decrease has $r\ge2$
by common support, and the same prime square cannot divide two of the
three lower entries. The two decreases therefore use different primes.

If $x\ge320$ and $320X^5\le Y^3$ as well, the two positions with a rise above
three and the two positions with a decrease have a common element. At that
position the two primes must differ. This is the statement of [mixed94](Drops94.lean).

## 4. Remaining gap

The new results impose necessary conditions. An arbitrarily large rise
remains compatible with the inequalities alone. The simultaneous rise
theorem has a lower threshold on $X$. Below the square, the two decreases
apply for every positive $x$, but their sizes and the other prime factors
are uncontrolled. The mixed conclusion only covers the upper part of
that range. No overall upper bound on the height of a match is used.

A useful further target is to bound the product of the three reduced
denominators $d_i=(x+i)/\gcd(x+i,y+i)$ in terms of the increases.
Every $\gcd(x+i,y+i)$ divides $D$ and the endpoints have common
divisor at most 2, so

$$
 2D\prod_i d_i\ \ge\ x(x+1)(x+2).
$$

This elementary observation gives a size requirement on the decreases.
A complementary upper estimate could make it incompatible with the
large increases. This is a research direction, outside the formal claims.

## 5. Verification

With Lean and leanc 4.24.0, Mathlib v4.24.0 and its dependencies on
LEAN_PATH, run the following from the repository root.

```bash
python3 -B stage94/verify94.py
```

The [verification log](verification.log) records the run with
`--prebuilt`, recompiling all 14 Stage 94 modules against the 54 previous
dependencies already built on LEAN_PATH. The default command also rebuilds
those dependencies. The script audits the axioms of every public theorem
and checks four statements against explicit signatures. The compiled plugin
for Trial94 is generated from the Lean source. The three new finite checks
in Even94, FastTable94 and SixTable94 use `native_decide`. Eight of the 26
public theorems use compiler trust. The two pair arguments and the proof
of the decreases use only the standard axioms.

The following independent Python checks count pairs with multiplicity
when duplicated by a CRT order. They do not supply inputs to Lean.

| Program | Pairs tested | Neighbor tests | Survivors |
|---|---:|---:|---:|
| [check_four94.py](check_four94.py) | 79,364 | 158,728 | 0 |
| [check_five94.py](check_five94.py) | 20,441,221 | 40,882,442 | 0 |
| [check_six94.py](check_six94.py) | 3,148 | 6,296 | 0 |

```bash
cd stage94
python3 -B check_four94.py
python3 -B check_five94.py
python3 -B check_six94.py
```

The counts are in [four94.log](four94.log), [five94.log](five94.log)
and [six94.log](six94.log). For six, Python uses the exact interval on
$Y$ while Lean checks both full progressions up to the last index and
uses the common size filter in Stage 93.
