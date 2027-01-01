# Stage 74 — normalized carries and stronger quartic obstruction

2027-01-01. Successor to stage 73 (PR #169).

## Results

The 142 inverse b=6 charts are reduced to **137**, by a stronger
common-depth square-root bound:

    d-6u > 84                 if u=3,
    d-6u > min(84,70+u)       otherwise.

The number of charts where the primitive fourth-root condition
applies has increased: **123 of 137** have d-6u<=144, instead of
the previous cutoff 118. With the inherited 2^(c-2)|(t-u),
the new theorem proves 2^(c-3)|p-1 and, for those 123 charts,
2^(c-2)|p-1.

In those small-gap charts, if c>=4, the multiplier m_p of the
principal order of 3 modulo p^6 must be odd. In 52 of the 123
charts, 3 divides u, so the prior coprimality gcd(m_p,u)=1
and m_p<=4 force m_p=1 **conditionally on c>=4**.
Filtering the exact previous order-pair list gives 1065 pairs;
371 of these are incompatible with c>=4 (694 remaining under that
additional assumption). These are conditional pair restrictions,
not additional whole-chart exclusions.

## Normalized carries

The proof of stage 73 uses the scaled half-inverse polynomial S with
scale M and the p-adic divisibility P^k | B=MZ-epsilon S.
But S≡M modulo M*2^(a-1), Z is odd, and epsilon=±1,
so **2M also divides B**. Since p is a prime greater than 2M,
the divisibilities combine. If in addition both Z and S are
divisible by 3 (for the indicated u values at depth seven), the
combined divisor is 6M P^k.

The earlier noncollision theorem excludes B=0. Whenever
|S| < (L-1)M P^k, with L=2 or 6 and L M | B,
the difference cannot be negative; the positive multiple implies
Z>P^k exactly, without losing the clearing denominator.
NormalizedCore74.lean proves the general
lemma using the two independent divisibilities.

For k=6, the standard magnitude bound always fits L=2. For k=7,
use cut r=1 for u=3, r=2 for u=5,7 and r=3 otherwise.
If rU<=p, the exact leading coefficient bound is
C_6 < (L-1) M r^6, with L=6 for u=3,5,7,15 and L=2 otherwise.
The stage-70 coefficient list proves divisibility by 3 in the
L=6 cases, using X=3q-1≡-1 mod3. Thus
Z>p^42 and 3^T>p^84. In the complementary rU>p branch the
depth-six bound gives 3^T>p^72; retaining U^(u-1) as in stage 71
and r^(u-1)<p yields d-6u>70+u.
For u=3 the cutoff r=1 is automatic, so d-6u>84.

## Higher roots

GeneralCollision74.lean proves an elementary 2-adic power-lift
lemma and extends noncollision to every power-of-two root: if the
scaled polynomial S≡M mod M*2^(a-s), exact equality MZ=±S would
force Z^(2^s)≡1 mod2^a, contradicting the original shifted equation.
The inherited a>=5 provides the needed baseline divisor for
s=2,3 (fourth/eighth roots), verified by exact integer coefficient
comparisons.

At depth six, the fourth/eighth root signed magnitude is small
enough for the normalized L=2 carry. Whenever Z≡±1 mod p,
Z>p^36, and therefore d-6u>36*2^s. For fourth roots this is >144;
for eighth roots it is >288 and exceeds the inherited cap.
For d-6u<=144 and 4|T, the fourth root must be primitive of order
four, hence 3^(T/2)=-1 mod p. Transferring this order through the
inherited power-of-two divisor of T gives the stated p-1 restriction.
An even m_p would instead make 3^(T/2)=1, so it is excluded.

## Verification

Six new Lean modules compiled in the same genuine Lean 4.24.0 /
Mathlib v4.24.0 environment against the actually built earlier
modules. Normalized carries, the refined gap, generalized
noncollision, strengthened fourth-root order and odd multiplier
proofs use [propext, Classical.choice, Quot.sound] only; no
sorryAx. Native_decide is used only for the finite counts.
Independent CSV enumeration in check74.py. Existing inherited
structural assumptions remain explicit; no general Erdős #850
solution, main-branch change, or EPaD submission.
