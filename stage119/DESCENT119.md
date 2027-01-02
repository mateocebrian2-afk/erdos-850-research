# Signed exponents at one finite progression

Use the [Stage 118 notation](../stage118/README_ETAPA118.md). Take a positive reduced step $u/v$ with $u\ne v$, $P=uv|u-v|(2u+v)$, and data $S_i,c_i,d_i,\epsilon,z$ of a surviving profile, with $a_i=c_i d_i$. Write

$$
 U_i(e)=a_i\prod_{q\in S_i}q^{e_i(q)}\quad (e_i(q)\in\mathbb Z).
$$

The sets $S_i$ of primes are disjoint. The chosen exponent residues $\epsilon_{iq}(L)$ for positive moduli $L$ are compatible under reduction. The seed includes a layer at $P$ and fixes the reduced denominators. The profile also gives the shifted local solubility of the linear equation as in [shiftLocal118](../stage118/Shift118.lean).

## A finite sufficient condition

Define

$$
 B=2uvP,\qquad H=B+\sum_{i=0}^2 2a_i,\qquad L_*=\varphi(B)\varphi(P^H).
$$

For any positive multiple $L$ of $L_*$, suppose there are **signed** exponents with $e_i(q)\equiv\epsilon_{iq}(L)\bmod L$ satisfying both equations over $\mathbb Q$,

$$
 U_0+U_2=2U_1+2u,\qquad U_0U_2=U_1^2+uU_1+uv.
$$

Then a genuine match exists at the step $u/v$. This is [mainDescent119](MainDescent119.lean). Even the linear equation alone forces **all** the prescribed exponents to be at least $B$. The theorem uses neither a finiteness hypothesis nor any lower bound on the signed variables.

This implication describes a way to recover an integer match. A match for the step need not respect these particular exponent classes. In particular this implication is not an assertion that the required simultaneous signed solution exists.

## Why the other two rows force a large exponent

Fix $p\in S_i$ and an integer $h\ge1$. Suppose only the two rows $j\ne i$ obey the chosen exponent classes modulo $\varphi(p^h)$. If the signed linear equation holds, [forceDescent119](ValDescent119.lean) gives

$$
 \boxed{\ h\le \nu_p(2a_i)+\max(e_i(p),0).\ }
$$

Indeed select a nonnegative modular solution modulo $p^h$ whose exponents are in these chosen classes and are all at least $h$. This uses the shifted local solubility, with progression modulus $\varphi(p^h)$ and shift $h$. Its row $i$ vanishes modulo $p^h$. At the other two rows every variable base is a unit at $p$ by disjointness. Euler's theorem identifies these two row values with the signed values modulo $p^h$ after clearing their unit denominators. Subtraction of the two linear equations then forces divisibility by $p^h$ of twice the numerator in row $i$.

More explicitly, split each exponent as $e_j(q)=e_j(q)^+-e_j(q)^-$. Use $X_j=a_j\prod q^{e_j(q)^+}$ and $Y_j=\prod q^{e_j(q)^-}$. Clear denominators in the rational equation with $Y_0Y_1Y_2$. Subtract the modular equation multiplied by this same product. All terms except row $i$ cancel modulo $p^h$, and the remaining coefficient is $1$ or $-2$. Therefore $p^h\mid 2X_i\prod_{j\ne i}Y_j$. Only the other denominators must be canceled, so the argument applies also when $p\mid Y_i$. Taking valuations gives the bound. See [FractionDescent119](FractionDescent119.lean), [UnitDescent119](UnitDescent119.lean) and [StepDescent119](StepDescent119.lean).

Now $p\mid P$ for every active prime, so $\varphi(p^H)\mid L_*$. Compatibility gives the required residue classes. The inequality $\nu_p(2a_i)\le2a_i$ implies $\max(e_i(p),0)\ge B>0$ for every exponent, hence $e_i(p)\ge B$. [positiveDescent119](PositiveDescent119.lean) also permits any smaller $H$ satisfying $H\ge B+\nu_p(2a_i)$ simultaneously for all active primes.

## Recovering the seed and a genuine match

The signed terms are now positive integers. Since $\varphi(B)\mid L$, the exponents reproduce the three profile values modulo $B$ by Euler's theorem on units and vanishing on nonunits. [SeedDescent119](SeedDescent119.lean) proves this and the equivalence needed to pass from the two exact equations to the two modular curve identities. In particular $U_i\equiv Z_i(z)\bmod B$ at the seed.

For any $M=P^k$ with $k\ge1$, the endpoint difference determines a lower residue $w\equiv z\bmod vP$ satisfying $2u(w+1)\equiv U_0-U_2\bmod 4uvM$. Both exact identities hold modulo $4uvM$, so [inverseProfile118](../stage118/CurveProfile118.lean) gives $Z_i(w)\equiv U_i\bmod vM$. The fixed lower residue ensures $\gcd(Z_i(w),v)=c_i$. Dividing yields the same positive representatives $U_i/c_i$ at every $M$. The support and initial layer tests recover the full layer at $M$. The uniform bound $U_0/c_0$ on one representative then gives a genuine match by [bounded116](../stage116/Branch116.lean). See [RecoverDescent119](RecoverDescent119.lean).

## Simultaneous local solutions and the remaining gap

[AlternativeDescent119](AlternativeDescent119.lean) gives an unconditional dichotomy. A surviving triple yields either a match or a family with the following property at **every** positive multiple $L$ of the displayed stride. The prescribed classes have nonnegative solutions to the simultaneous curve equations modulo every $M>0$, but no signed solution to the two exact equations over $\mathbb Q$.

For the local assertion take $N=L^2M$. We have $L\mid\varphi(N)$ since $\varphi(L^2)=L\varphi(L)$. The profile exponents at $N$ agree with the prescribed residues modulo $L$ and work simultaneously for both curve congruences modulo $M$. The Lean statement uses the linear equation and the squared difference $(U_0-U_2)^2=4u(U_1+u-v)$ for the local side. If the product congruence is preferred, take these same two congruences at $4M$ and subtract the squared difference from the square of the sum. Cancel 4 to get the product congruence modulo $M$, including at even moduli.

All the stated Lean implications use only the formal hypotheses. The stride is a convenient sufficient choice and may be extremely large. The missing step is a principle producing a simultaneous signed solution over the rationals. For a profile at a step with no match the theorem instead gives a fixed progression with a failure of that principle. It does not by itself rule out a surviving profile.
