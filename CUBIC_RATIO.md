# Inverse search from a cubic ratio

Contribution prepared with ChatGPT at the request of Luis Cebrian Fraile.
Partial result for review. No priority claim or independent verification.

## Why this parameter

The [ABC gain preprint](https://arxiv.org/abs/2612.20200) uses the fact
that every upper prime divides the gap. This implication alone permits
extra primes below. [Chowdhury's manuscript](https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex)
gets a middle valuation witness for coordinatewise divisibility and asks
about coupling coordinates in general. We adapt that valuation comparison
to a rational multiplier and use both endpoints to control its exceptional
case. This does not settle the general coupling question.

Let $m=x+1$, $n=y+1$, with $2\le m<n$ and equal prime supports at
shifts $-1,0,1$. Reduce both fractions to positive coprime terms separately.

$$
\frac{a}{b}=\frac{n-m}{m^3-m},\qquad
\frac{U}{V}=\frac{m^3}{n},\qquad E=\operatorname{rad}(m^2-1).
$$

**Claim.** Every solution satisfies

$$
E\mid U-V,\qquad 0<E\le |U-V|<\frac{|b-a|}{a}V.
$$

Every prime $p\mid V$ satisfies

$$
v_p(n)>3v_p(m),\qquad v_p(|b-a|)=2v_p(m)>0.
$$

In particular, if every prime of $|b-a|$ has odd valuation, including
the empty factorization of 1, then $b>(E+1)a$. By the project's
[computer-assisted pair bound](PAIR_RADICAL_BOUND.md), this **excludes
all such reduced fractions with $b\le 2\,000\,001a$**, with no height
bound or assumption that any lower coordinate divides its partner.
For example take $a=q+3$, $b=3$ for any prime $q>3$. These reduced
fractions lie outside the coordinatewise-divisible branch, where the
reduced denominator divides 2 since the lcm of the lower triple is
$(m^3-m)/\gcd(m-1,m+1)$. This example needs only $a>b$.

## Proof

If $U=V$ then $n=m^3$. Every prime of $m^2+m+1$ must divide $m-1$
by the left support equality. Only 3 can do so. For $m=1\pmod 3$
the factor is 3 modulo 9, impossible since it exceeds 3. Thus
$U\ne V$ and $a\ne b$.

For each prime of $m-1$ or $m+1$, the two centers are simultaneously
1 or simultaneously $-1$ modulo that prime. Reduce $Un=Vm^3$ to obtain
$E\mid U-V$, also for 2. Direct subtraction gives

$$
\frac{|U-V|}{V}=\frac{|b-a|(m^2-1)}{a(m^2-1)+b}<\frac{|b-a|}{a}.
$$

If $p\mid V$ then $v_p(n)>3v_p(m)$ and the center support equality
gives $p\mid m$. In $bn=am^3+(b-a)m$, the left side has valuation
strictly above $3v_p(m)$. Dividing by $m$ and reducing modulo $p$
gives $p\mid b-a$, so $p\nmid ab$. The two terms on the right must
therefore have equal valuation, as claimed. Without an even positive
valuation in $|b-a|$ we have $V=1$, hence $|b-a|>Ea$ and $b>(E+1)a$.

More generally if $a>b$ then $V>E$. Large denominators can still be
powers of a single prime. The argument does not bound those exponents.

## Exact inversion and remaining work

Fix $U,V$. All endpoint primes belong to the prime divisors of $|U-V|$.
Every prime of $UV$ must divide both centers by equal center supports.
Feed these allowed and required sets into the [affine generator](AFFINE_ENDPOINTS.md).
For every returned $m$, compute $n=Vm^3/U$ exactly and check order,
integrality and all three supports. Completeness follows from the
generator's coverage and the necessary conditions above. Final checks
give sufficiency. Factoring by trial division and solving Pell equations
are intended for modest parameters. There is no global bound on $U,V$.

Run `python cubic_ratio_controls.py`. The middle-only controls give
1,265 pairs with 303 nonintegral cubic ratios. For coprime distinct
$1\le U,V\le40$ and $2\le m\le200$, direct enumeration agrees on
16 preliminary candidates. For example $(3,81)$ passes the pool for
$(U,V)=(1,3)$ but fails exact endpoint equality. These are relaxed
controls, not solutions or a rerun of the pair bound.

A next target is to control the primes of $V$ jointly. For each such
prime with $e=v_p(m)$, division of the center identity gives

$$
a(m/p^e)^2\equiv (a-b)/p^{2e}\pmod {p^{v_p(V)}}.
$$

The same $m$ must satisfy all these congruences and both endpoint
restrictions. A uniform obstruction or a bound on the remaining parameter
families is missing. The separate branch $V=1$ still allows large $b/a$.

One immediate strengthening is implemented in `possible_primes`. For
odd $p$ with $v_p(|a-b|)=2e>0$, the unit $a(a-b)/p^{2e}$ must be a
square modulo $p$ if $p\mid V$. If no prime remains, the same $V=1$
exclusion applies. For example $a/b=11/2$ has difference 9, but the
unit is 11, a nonsquare modulo 3. More generally $a=q^2+2$, $b=2$
for any odd prime $q$ with 2 a nonsquare modulo $q$ fails this test.
