# Stage 82 — three columns and the least period in the cubic branch

This continues [stage 81](../stage81/README_ETAPA81.md). For $b=6$ and
$u=3$ there were 24 possible values of $k$. The new analytic argument
reduces the list to 20 and also bounds a second factor $j$. A finite
field calculation leaves **only $k=1$ among the 24**. The resulting
necessary conditions do not establish existence or nonexistence of a
tuple, or settle Erdős #850.

## Scope and proof status

Use Cubic850.Family850 with primes $p\ge5$, $q\ge11$, exponents
$a,c\ge3$, $d\ge5$, $r>0$, $t>6$, and

$$
2^a p^6+1=3^r q,\qquad 2^c p^d+1=3^t q^3 .
$$

Assume $970000000000000<p$ and $c<a$. The initial reduction gives $r=1$.
There is no upper bound on $2^a$. Write $P=\log p$, $w=t\log3/P$ and

$$
T=t-3,\qquad g=\gcd(T,p-1),\qquad h=\operatorname{ord}_p(9),
\qquad k=T/g,\qquad j=g/(2h).
$$

The following inputs are distinct.

* [scope80](../stage80/Range80.lean) means $p\le3^{5000}$ or the
  external [MatveevQThree78](../stage78/PrimeMatveev78.lean) proposition.
* [screen82](Normalized82.lean) is the explicit finite statement checked
  by [period82.cpp](period82.cpp).
* [lifts82](Lifts82.lean) is a second set of finite statements checked
  by [lift82.cpp](lift82.cpp).

The C++ programs run outside Lean. The axioms audit checks the Lean
proofs of implications. It does not discharge these inputs.

| Lean result | Extra inputs | Conclusion |
|---|---|---|
| [signed82](Signed82.lean) | None | Positive $k,j$, $T=2hkj$, $\gcd(kj,3)=1$, $12kj<w$ |
| [caps82](Caps82.lean) | scope80 | $w<720$ for the whole cubic branch |
| [sharp82](Cubic82.lean), [twenty82](Main82.lean) | scope80 | $kj\le29$, eliminating $31,32,34,35$ |
| [among82](Order82.lean) | screen82 and membership in the original list | $k=1$, without a logarithmic forms premise |
| [binary82](Main82.lean), [plus82](Plus82.lean) using [baseResidues82](Normalized82.lean) | screen82 | $c=3$, $a\equiv1\bmod12$, $p\equiv7\bmod24$, $p^6\mid 3^h+1$ |
| [orderRigidity82](Order82.lean) | scope80, screen82 | $k=j=1$, $T=\operatorname{ord}_p(3)=2h$ |
| [screenedLarge82](Lifts82.lean) | screen82, lifts82 | $5354228880\mid t-1$ and $p>3^{1000000}$ |
| [screenedLarge82](Lifts82.lean) | All three | $p>3^{7436429}$ |

In particular the two finite computations exclude the whole direct range
$p\le3^{5000}$ under our hypotheses. For any remaining prime the use of
scope80 requires the external logarithmic forms proposition. Testing the
24 specified multipliers individually and showing that the list is
exhaustive for arbitrary primes are separate deductions.

## Interpolation at the least signed period

By [stage 79](../stage79/Main79.lean), $p^6\mid3^g-1$. Since $g$ is
even we have $h\mid g/2$. The multiplier $j$ is positive and less
than $p$. Lifting the exponent transfers the full $p^6$ divisibility
from $9^{hj}-1$ to $9^h-1$. The signed square root gives $p^6<3^h$.
See [Period82](Period82.lean).

Put $m=kj$ and choose $z=\pm3^h\equiv1\bmod p^6$. Write $2m=3v+s$,
where $s=1$ or $2$, and set $x=(1+2^ap^6)z^v$.
[fold82](General82.lean) proves

$$
x^3z^s=1+2^cp^d,\qquad x,z\equiv1\pmod{p^6},\qquad
3\log |x|\le dP,\qquad 2m\log |z|\le wP.
$$

Suppose $m\ge30$. Coprimality with 3 gives $m\ge31$ and $w>372$.
Then [short81](../stage81/Short81.lean) gives $d>69696$, enough for
the three columns, since $10000b=60000$. The previous bound on $d$
is $1200000000000$. Apply [triple81](../stage81/Triple81.lean) to
the new coordinates. The table gives bounds
$\log |z|\le W_z bP$ and the parameters used in [gridBound82](Cubic82.lean).

| Range | Strict ceiling on $w$ | $W_z$ | First column fraction | Third column fraction | Height fraction |
|---|---:|---:|---:|---:|---:|
| $t<100w$ | 606 | 1.706 | 0.5300 | 0.1400 | 0.9070 |
| $100w\le t<1000w$ | 665 | 1.880 | 0.5100 | 0.1600 | 0.9680 |
| $1000w\le t$ | 720 | 1.982 | 0.5026 | 0.1650 | 0.9965 |

The middle column fraction is $0.334$ throughout. Each row contradicts
the nonzero interpolation estimate. This proves $m\le29$.

## How the determinant improves the ceiling

In the ternary determinant the modulus exponent is the family exponent
$t$. [Newton82](Newton82.lean) keeps the linear correction modulo
$3^{2t}$. This yields two Newton families with weights $f(i)$ and
$t+f(i)$, where $f(i)=i+\lfloor i/3\rfloor+\lfloor i/9\rfloor$.
The remaining columns have weight $2t$.
[Weights82](Weights82.lean) and [Energy82](Energy82.lean) bound the
total weight using a threshold $xK-3$. For $\rho K\le t$, $W\le2\rho$
and $1\le k_0\le K$, choose $x=(13W/9+\rho)/2$. The normalized lower
bound after the row cost is

$$
Wx-\frac9{26}\bigl(x^2+(x-\rho)^2\bigr)-\frac32 W-\frac{2W}{k_0}.
$$

For the real estimate replace $(\ell,n)$ by $(\ell,n+s_0\ell)$, where
$s_0=\lfloor P/(2\log2)\rfloor$. The two mixed coefficients now have
absolute value at most $0.521P$. [Minor82](Minor82.lean) proves
nonvanishing after this change of coordinates, and [Cauchy82](Cauchy82.lean)
bounds the two mixed contributions. [Techo82](Techo82.lean) includes
the increased size of the nodes. [Close82](Close82.lean) and
[Transfer82](Transfer82.lean) give the contradiction criterion.
The three rational parameter choices in [Plans82](Plans82.lean)
are checked with [rationalPlan82](Plan82.lean) in Lean.

## Arithmetic and the remaining obstruction

The [finite checks](PERIOD82.md) force $T\equiv-2\bmod1680$
and exclude every odd prime divisor of $T$ below 37. Thus $T/2$
has no prime divisor below 37. In particular every positive divisor
at most 35 of $T/2$ equals 1. This applies to $k$ when testing the
old list, and to $kj$ under the new bound.

The dyadic valuation gives $c=3$. The congruence for the normalized
exponent gives $(a/6)d\equiv2\bmod210$, with integer division here.
Consequently $a\equiv1\bmod12$. The two equations modulo 64 and 3
give $p\equiv7\bmod24$. Quadratic reciprocity excludes the positive
sign for $3^h$ modulo $p$. With the interpolation hypothesis this becomes

$$
T=\operatorname{ord}_p(3),\qquad
p^6\mid3^{T/2}+1,\qquad v_p(3^T-1)=6.
$$

There is a specific limitation to extending only the modular tests.
[escape82](Escape82.lean) proves that for every modulus $M\ge2$,
$A=R=1$, $U=M-2$ passes all the normalized local tests for every $D$.
Take $y=1$ in every auxiliary field. This gives
$3^{M-2}(1+2)^3-1=2$ in the field. For the moduli used here one can
take $D=1$ to meet all elementary residue conditions as well.
Such a local choice does not construct an integer solution.

A remaining objective is to use the exact order and the full prime
power divisibility jointly with $8p^d+1=3^tq^3$ to rule out $k=1$.
The congruence on $t-1$ also gives the integral equation
$8p^d+1=3X^3$ with $X=3^{(t-1)/3}q$.

## Reproduction

Use Lean 4.24.0, Mathlib v4.24.0 and Python 3. Unpack
`research-snapshots/2026-12-30-stage29/Residuo15_850_fuentes.zip`
and pass the directory containing Finitud850.lean.

    lake env bash /path/to/repo/stage82/verify82.sh /path/to/Residuo15_850

The default rebuilds all transitive project sources. The recorded
[run](verification.log) reused earlier compiled dependencies with
`--reuse`. All 25 new modules are rebuilt in an empty directory.
The script checks the generated plans byte for byte and audits the
public theorem reports. The finite computations are separate.

    bash stage82/verifyFields82.sh
    DIRECT=1 bash stage82/verifyFields82.sh

The second run compares literal sixth powers using native remainders.
The full CSV can be generated with [period82.cpp](period82.cpp).
See [PERIOD82.md](PERIOD82.md) for the enumeration and checks.
