# Stage 63 — Uniform external exponent cap and exact rational reconstruction

31 December 2026. **Research on the restricted Family850, not a resolution
of Erdős #850**. The inverse branch from the previous stages satisfies

    2^a p^b + 1 = 3q
    2^c p^d + 1 = 3^t q^u
    c < a, (u+2)b < d, b >= 6, 3 <= u < t/2, t < 2p,
    p > 10^8, p and q prime, q > p^b,
    gcd(t,u)=1, u odd, p not dividing t-u,
    p^(2b) <= 3^(t-u).

The last constraints are inherited from the original stage 23 structural
and algebraic reductions. In particular the half-shift inequality follows
from p^b < 3^((t-u)/2). The new proofs explicitly take the relevant
inherited conditions as premises.

## 1. An absolute exponent cap, using the previously cited explicit abc

Let K be any valid constant in the inequality C <= K rad(ABC)^2 for
positive coprime A+B=C. Use it on the **right equation alone**:
the radical of (2^c p^d)*1*(3^t q^u) divides 6pq. Hence

    3^t q^(u-2) <= 36 K p^2.

Since q>p^b and u>=3,

    3^t p^(b(u-2)-2) < 36 K.

The half shift supplies 3^t >= 3^u p^(2b), giving the stronger budget

    3^u p^(bu-2) < 36 K.

At p>10^8, b>=6, u>=3, this forces

    K > (27/36) (10^8)^16 = 7.5 * 10^127.

Thus an exponent-two abc bound with K <= 10^127 **would eliminate the
entire inverse family** (subject to the inherited reductions). This is
a quantitative target, not a currently established constant.

The explicit abc statement already used in the repository's
EFFECTIVE_FINITENESS.md gives exponent 2 by setting n=0, with
K=tower(3,90). Write K=2^A, where A=tower(2,90)=2^(2^90).
Using p>2^26, 3>=2 and 36<2^6 proves the joint bounds

    t + 26 b(u-2) < A+58
    157 u < A+58.

These are uniform in p. They are **astronomically large** and are not
a practical computational solution. This is a new direct parameter
budget for Family850, rather than a new proof of abc or the ambient
finiteness result for arbitrary triples.

The Lean definition PublishedAbc63 copies the arithmetic statement of
AbcInequalityRationals.Statement, renamed and with the original placeholder
theorem omitted. The original source was fetched at commit d4095ec,
SHA-256 3272d992967acfe7799c9d401e6b77ae1fe6ff5dc43827cfd61ddfb9d7e8f1af.
The proof of abc itself was not rebuilt here. The published machine
verification is reported at https://math.mit.edu/~drew/alpoge-anon-claude/
and human mathematical review remains a separate issue. The new
Lean theorem has PublishedAbc63 as an explicit hypothesis.

## 2. New arithmetic reduction without abc

Fix p,a,b. Put P=p^b, U=2^a and T=t-u. The original equations imply

    3^T (1+PU)^u = 1+2^c p^d.

Since d>=2b, 3^T=1 mod P. Let h be the minimal positive order of 3
modulo P. It exists for any solution and divides all possible T.
Write T=hk and 3^h=1+PA. Reducing the original equation modulo P^2
and using the binomial first-digit identity gives

    k A + u U = 0 mod P.

Here 0<k<2p, 0<u<p and gcd(k,u)=1 (because gcd(T,u)=1). If there
were two candidates with the same p,a,b, the above line would imply

    U (k2*u1-k1*u2) = 0 mod P.

U is coprime with P, and both unsigned cross products are smaller than
2p^2<P. Therefore the determinant is exactly zero over the integers.
The two reduced fractions u1/k1 and u2/k2 coincide, which proves
u1=u2, k1=k2 and t1=t2. The left equation fixes q. Factorization of
3^t q^u-1 into the powers of 2 and p fixes c,d uniquely.

**For each triple (p,a,b), there is at most one completion
(q,c,d,t,u) of the inverse equations with the inherited conditions.**
This is a uniqueness result, not an existence assertion.

## 3. Exact recovery by continued fractions

The residue r = -A U^(-1) mod P determines the modular line.
A genuine candidate has u = r*k - m*P for an integer m, and

    |r/P - m/k| = u/(kP) < 1/(2k^2).

Indeed 2uk < 4p^2 < P; gcd(m,k)=1 follows from gcd(u,k)=1
(and, for actual shifts, gcd(k,P)=1 since p does not divide T).
The classical Legendre criterion for continued fractions implies m/k
is a convergent of r/P. We only need inspect these finitely many
convergents, instead of enumerating all u,t.

For an actual prime p, h can be found as ord_p(3): h divides T and
p does not divide T; by LTE, v_p(3^T-1)=v_p(3^h-1), so if
3^h is not 1 modulo p^b there is no candidate. If it is 1, the order
modulo p^b equals h. All residue calculations use modular
exponentiation, including A modulo P by 3^h modulo P^2. The code
also checks the necessary congruence modulo P^5 and offers exact
factorization for small enough inputs.

reconstruct63.py implements rational reconstruction and the finite
completion test. The independent synthetic audit checked every
reduced (k,u) with p in twenty small primes, b=6,7, 0<k<2p,
0<u<p, gcd(k,P)=gcd(k,u)=1, plus deterministic random residues:
97,590 reduced synthetic pairs, 109,590 residue checks, all passing.
This is algorithm validation, not a search of the actual p>10^8 region.
The Legendre criterion and LTE used for the Python implementation are
standard mathematical arguments, not additional Lean verification of
the code's coverage. The uniqueness theorem is proved in Lean directly.

## 4. A proved stronger spacing restriction

If a2>a1 and R=2^(a2-a1) satisfies 2p^2 R <= P, the first-digit
congruences for the same p,b imply k2 u1 = k1 u2 R. As both fractions
are reduced and u is odd, this forces u1=u2=u and k2=R k1.
Consequently T2=R T1. The two actual shifted equations modulo P^3
then imply

    (1+PU)^(Ru) = (1+PRU)^u mod P^3.

Compare the quadratic terms in the two binomial expansions (double
both expansions to avoid fractions). After cancelling the identical
constant and linear terms, and P^2, this gives

    u R (R-1) U^2 = 0 mod P.

Since u<p and R,U are powers of 2, the coefficient u R U^2 is coprime
to P; hence R=1 mod P. But 1<R<P, contradiction.
Thus a2-a1 must be large: 2p^2 * 2^(a2-a1) > p^b.
The individual modular lemmas and the direct equation wrapper are
in Spacing63.lean; see the build report for verified scope.

## 5. Reproduction and scope

Lean 4.24.0, Mathlib v4.24.0 (f897ebcf72cd16f89ab4577d0c826cd14afaafc7).
Set LEAN_PATH from the Mathlib environment and run verify63.sh.
The abc bridge is explicitly conditional on the published statement;
the arithmetic uniqueness and scaling obstruction do not use abc or
Matveev. No original structural source was rebuilt in this stage;
the inherited hypotheses are explicit. No merge to main, no external
submission, and no global nonexistence conclusion.

Next goal: obtain a practical uniform bound that does not inherit the
huge tower constant. In parallel use exact reconstruction and spacing
to avoid testing every shift or every nearby a. A reduction in search
dimension is not itself resolution of the original problem.
