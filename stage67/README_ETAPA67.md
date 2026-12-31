# Stage 67 — Formal p-tail reduction and a low-height ternary determinant

31 December 2026. **A restricted-region result on Family850, not the
whole inverse orientation or Erdős #850.** The inherited hypotheses
are explicit in the Lean theorem, including the published Dorais–Klyve
p lower bound, stage-62 degree cap, primitive exponents and the
stage-23 ternary dichotomy.

## 1. Formalize the 83 p-tail exclusions of stage 66

Write P=p^b, U=2^a, C=3^(t-u). The shifted equation is
C(1+UP)^u=1+2^c p^d.

For u=3,5,7 and k even, 2<=k<=30, define

    S_k = sum_{j=0}^{k-1} (-1)^j choose(u+j-1,j)(PU)^j.

NegativeTail67.lean proves the finite inverse polynomial identity
for depth 30 separately for u=3,5,7, by exact integer ring
normalization. A generic truncation lemma then gives
(1+x)^u S_k=1 modulo x^k for every k<=30.
Combining with the actual shifted equation shows C=S_k mod P^k
whenever kb<=d. There is no assumed formal series identity.

Because U<=p and k<=b, each coefficient choose(u+j-1,j)U^j is
less than P/2. For the binomial coefficient use symmetry:
choose(u+j-1,u-1)<=36^6, and 2*36^6<970000000000000<p.
The signed tail has increasing absolute values and last sign
negative, so -P^k/2<S_k<0. Hence C>P^k/2.

On the other hand, c<a gives the strict integral estimate
C<p^(d-bu). If d-bu<kb this is impossible, since p>2.
PTail67.lean proves this directly from the original equations.

Remainder21_67.lean checks the finite list using the native decision
procedure. Starting with the five (u,b,g) charts of stage 66,
D coprime to 6 and B, and u(b+1)<D, gD<1000+u(b+1), the chosen depth is

    k = min(b, 2 floor(d/(2b))).

The remaining 21 integer choices are precisely the archived stage-66
list: seven each for u=3,5,7, all b=30, g=5.
The other 83 are now formally excluded under those hypotheses.

## 2. A stronger determinant plan tailored to the entire low-height region

This second approach is independent of the p-tail and addresses
the full stage-66 five-chart region at once.

Previously the ternary determinant used a 1000 threshold on
w=t log(3)/log(p), with height ratio L=34. But the new lower bound
p>9.7e14 gives t>=31w, and low-height nontrivial g has much smaller
height ratio. In fact, 2^a<=p, q<=p^(b+1), g>=5, b>=30, u>=3,
D>u(b+1), d=gD imply

    d < w+u(b+1),    d > 5u(b+1),
    w > 4u(b+1) >= 372.

The large ternary alternative 3^(33t)<q^u would imply
33d<34u(b+1), impossible. Thus 3^t<p^1000, hence w<1000.
The actual second equation also yields

    t log(3) < c log(2)+d log(p) <= 2t log(3).

LowHeightInputs67.lean proves exactly these inequalities.
The fixed plan is

    W=16, H=18, r=16, R=16.16, D_plan=1,
    k=500, F=500, K=floor(t/16), L=2.

On 372<=w<=1000, t>=31w, all the plan hypotheses can be established
by explicit inequalities. In the upper21 expression, A<=0.8,
sqrt(A^2+0.631^2)<=1.02, and the other square root <=272.
The first term is at most 56 and the logarithmic term at most 57, so
upper21<=113<120=lower21. LowPlan67.lean proves this plan using the
real logarithm and square root bounds.

## 3. Generalize the existing determinant link, not its determinant

An important audit of the original Techo21.lean found that the
thresholds 1000<=w and 1000<=c are used ONLY to establish positivity.
TechoLow67.lean copies the original proof and generalizes those
premises to 0<w and 0<c; the grids, estimates and formulas are
unchanged. Public link names are renamed to avoid collisions.
TernaryLow67.lean copies the original Ternaria21.lean determinant
proof (energy, close and signed congruence, omitting the unrelated
last theorem and imports); its link is generalized in exactly
the same way. All actual original dependencies are compiled from
the stage-29 source ZIP. See BUILD_RESULT67.txt for verified status.

With the plan in section 2 and primitive gcd(c,d)=1, odd d and
3 not dividing d, the generalized signed determinant contradiction
applies. LowHeightClose67.lean contains the original-equation wrapper
and the stage-66 region closure theorem. This is a closure of the
low-height, nontrivial-g, odd u<=15 region only, not a proof for g=1,
higher dyadic height or arbitrary u.

## 4. Verification

Lean 4.24.0, Mathlib v4.24.0 commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
The inherited stage-65/66 modules are recompiled. The finite table
uses Lean's native compiler trust axioms, explicitly reported.
The published p threshold and analytic degree cap remain explicit
hypotheses; neither is newly derived by these proofs.

See BUILD_RESULT67.txt for exact axiom reports and any outstanding
verification. Reproducible sources are kept in this branch.

**Verified outcome:** the final closeFive67 theorem compiles using
only propext, Classical.choice and Quot.sound. It derives its needed
D lower bound directly from the stage-66 analytic lemmas and does
not rely on the native finite table. Thus the entire specified
region is excluded, independently of the finite 83-case p-tail
certificate. Published/external inherited conditions remain explicit.
