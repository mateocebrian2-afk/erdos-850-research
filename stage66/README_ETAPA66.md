# Stage 66 — Joint binomial residue bound and five low-height charts

31 December 2026. **Partial progress on restricted inverse Family850,
not the full Erdős problem.** All structural hypotheses, the earlier
ternary dichotomy, stage-62 cap, and published Dorais–Klyve prime lower
bound are kept explicit. The new modular argument is exact.

## 1. A joint modulus forces a large dyadic determinant

Put X=3q-1, Y=2^c p^d, g=gcd(b,d), B=b/g, D=d/g and J=aD-cB.
The stage-65 exact determinant valuations show that for any odd
positive k<=u, k<=t,

    (3q)^k divides (3q-1)^D - 2^J.

This uses BOTH primes 3 and q, rather than a q-only congruence.
Let m=3q and take k<=D+1, D odd. Truncate

    (1-m)^D = S mod m^k,
    S=sum_{j=0}^{k-1} (-1)^j choose(D,j) m^j.

If every coefficient fits in a base-m digit and
2*choose(D,k-1)<m, then the signed summands have strictly increasing
absolute values. Since k is odd, 0<S<m^k/2. The oddness of D yields
m^k divides 2^J+S. Positivity therefore implies

    (3q)^k < 2 * 2^J.

The formal proof establishes both the tail divisibility and sign
bound, rather than assuming a numerical digit pattern. A simple
sufficient criterion for the coefficient conditions is D<p and
k-1<=b: choose(D,j)<=D^j<=p^b<q, using the left equation bound.
These results are in BinomialTail66.lean and InverseGap66.lean.

## 2. Combine with the ternary determinant to restrict g

Suppose 2^a<=p^r for an integer r>=1. If D>=k, then the lower bound
above forces

    b*k < r*(D-k).

Otherwise 2*2^J<=2^(aD)<=X^k<(3q)^k (using cB>=1),
contradicting the joint residue lower bound.

Use k=u and the inherited ternary dichotomy:
3^t<p^1000 OR 3^(33t)<q^u.
The original equation and 2^a<=p^r give, respectively,

    d < 1000 + u*(b+r),
    33*d < 34*u*(b+r).

As d=gD and rD>u*(b+r), it follows that

    g*u*(b+r) < 1000*r + r*u*(b+r)
    OR
    33*g < 34*r.

Both implications are proved over integers, without rounding
logarithms. In particular for r=1, g>=5, the large ternary alternative
is impossible and the small branch forces (g-1)u(b+1)<1000.

## 3. Five finite remaining charts for low height and u<=15

In the region 3<=u<=15 odd, 2^a<=p, g>=5, the earlier
integer degree cap d<=2u(700000001000+26200000000u) and
p>970000000000000 imply D<p. Also g coprime to 6,
6|b and g|b imply b>=30, so u-1<=b automatically.
The above inequality reduces b to <84 and the exact finite
enumeration gives only

    (u,b,g) = (3,30,5), (3,42,7), (3,60,5), (5,30,5), (7,30,5).

All other charts in this **specific** region are excluded.
LowHeightRemainder66.lean includes the native finite check and
original-equation wrapper. For these five charts, we also prove

    D>u(b+1),     gD<1000+u(b+1).

The inherited gcd(D,B)=gcd(D,6)=1 gives respectively 42,11,18,25,8
integer choices of D, totaling 104. These counts are independently
enumerated in finite_charts66.csv, not a proof that any survives
the original equations.

## 4. Additional analytic p-tail reduction (not yet formalized in Lean)

There is an exact further argument on the 104 finite choices.
Set P=p^b, U=2^a<=p and C=3^(t-u). The shifted equation gives
C(1+UP)^u=1+2^c p^d. For any even k with kb<=d,

    C = sum_{j=0}^{k-1} (-1)^j choose(u+j-1,j)*(UP)^j mod P^k.

This truncated inverse follows from multiplication by (1+UP)^u;
the constant coefficient is 1 and every coefficient of degree
1 through k-1 is 0. For the finite choices take
k=min(b, 2 floor(d/(2b))). On the five charts k<=30, u<=7.
The exact coefficient convolution is checked for each occurring
(u,k) by audit66.py, using only small integer arithmetic.

Since U<=p, j<=k-1<b and 2*choose(u+j-1,j)<970000000000000<p,
all absolute coefficients choose(u+j-1,j)U^j are <P/2.
The alternating summands have increasing absolute values and the
last sign is negative. Thus the truncated inverse lies in
(-P^k/2,0), forcing C>P^k/2.

But the original equation and c<a give

    3^(t-u) = (1+2^c p^d)/(1+UP)^u < p^(d-bu).

Indeed 1+2^c p^d <= 2^(au) p^d, and (1+UP)^u > 2^(au)p^(bu).
If d-bu<kb, then C<p^(kb-1)<P^k/2, impossible.
This eliminates 83 of the 104 D choices; the remaining 21 are

    (3,30,5): D=199,203,205,209,211,215,217
    (5,30,5): D=211,215,217,221,223,227,229
    (7,30,5): D=223,227,229,233,235,239,241.

The other two charts disappear under this additional argument.
The coefficient checks and enumeration are exact, and the argument
above is supplied explicitly, but the negative-exponent truncation
and p-tail exclusion have NOT yet been formalized in Lean. In
particular do not conflate this extension with the Lean-verified
five-chart result.

## 5. Scope and verification

Lean 4.24.0, Mathlib v4.24.0 commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
The genuine stage-65 determinant valuation module was recompiled.
Three new modules compiled with no sorryAx. The finite table uses
Lean's native decision procedure and its compiler trust axioms;
the general binomial and height arguments use standard axioms.
See BUILD_RESULT66.txt. The external published prime threshold
is an explicit premise, not a new local exhaustive computation.

The new contradiction is restricted to the specified low-height
small-u nontrivial-g region. It does not exclude g=1, higher height
or arbitrary u. Next: formalize the additional p-tail argument and
attack the 21 residual D choices or use a sharper ternary cutoff.
