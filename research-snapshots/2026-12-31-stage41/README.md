# Stage 41 — Inverse-root sieve and uniform prime-exponent Padé arithmetic

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).
Date: 2026-12-31. Builds on merged PR #138 (Stage 40).

**Status:** New finite exclusion of the descending quintic and septic
families, based on the previous coupled height inequality. Also new
unconditional algebraic results for every prime exponent, and an exact
asymmetric sparse Padé construction. Neither the finite sieve nor the
approximant experiments prove the remaining **unbounded** cases of #850.

## 1. Inverse-root reduction and an interval certificate

In the descending family, the earlier reductions supply

    3^t q^u = 1 (mod 2^c), gcd(t,u)=1, q odd,
    t log 3 <= log q,
    u log q + ((t+u)/2) log 3 <= c log 2,
    b >= 1002, c > 26 b u.

For u=5 or 7, put r=t mod u, Y=3^(t/u) q (integer quotient).
Then 1<=r<u, Y is positive odd, and

    3^r Y^u = 1 (mod 2^c).

The coupled height inequalities from Stage 38 imply the exact integer
inequalities

    u=5:  Y^55  <= 2^(12c),
    u=7:  Y^105 <= 2^(16c).

Reduction41.lean derives these statements from the original hypotheses,
including the logarithmic-to-integer conversion in Sieve41.lean.

**Interval lemma.** Let 3^r R^u=1 (mod 2^v), R odd and
0<=R<2^v. Every candidate with c>=v has Y=R (mod 2^v): cancel
3^r, then apply odd-power cancellation modulo 2^v (Stage 38).
In particular Y>=R. If R>=2^h and B*h>A*U, no candidate with
v<=c<=U can satisfy Y^B<=2^(A*c), since

    Y^B >= 2^(B*h) > 2^(A*U) >= 2^(A*c).

This proves a whole interval at once. The general Lean lemma
`excludeInterval` uses only standard axioms, not computation.

## 2. Concrete certificates and independent exact verification

Take v=2^k, h=v-64. For u=5 use U=4v and (A,B)=(12,55);
for u=7 use U=6v and (A,B)=(16,105). For every v>=65536
the strict inequalities B*h>A*U hold. The intervals overlap.

We calculate R by Newton doubling, starting at x=1 mod 2.
If x is a root at precision w, with M=2^(2w) and I=u^(-1) mod M,
take

    x_new = x * (1 - I*(3^r*x^u-1)) mod M.

Indeed f(x_new)=0 mod M because f(x)=0 mod 2^w and
f'(x)*x=u*(1+f(x)). This explains the algorithm, but
the certificate independently checks **all four** properties:
R odd, R<2^v, R>=2^(v-64), and 3^r R^u=1 mod 2^v.
No correctness assumption about the root algorithm is used by Lean.

Cert41.lean checks k=16..20; CertBig41.lean extends this to k=16..26
using native_decide, for all 4 quintic residues and all 6 septic
residues. The resulting formal exclusions (CloseBig41.lean) include the previous lower
bounds c>130260 and c>182364, respectively:

| exponent | entire finite interval excluded in Lean |
|--|--|
| 5 | 65536 <= c <= 268435456 |
| 7 | 65536 <= c <= 402653184 |

The direct original-hypotheses theorems are descendingQuinticBig
and descendingSepticBig. They are conditional only on the stated
descending congruence, coprimality, height and size conditions.

The separate C++/GMP implementation sieve41.cpp independently verified
the same modular and size conditions for every k=16..26, with exact
integer arithmetic, for all ten r. The recorded output sieve41.log
independently confirms the same exclusions:

| exponent | entire finite interval excluded by independent GMP computation |
|--|--|
| 5 | 65536 <= c <= 268435456 |
| 7 | 65536 <= c <= 402653184 |

Both these finite intervals are also proved in Lean by CertBig41 and CloseBig41.
Run: g++ -O3 -std=c++17 sieve41.cpp -lgmpxx -lgmp -o sieve41;
then ./sieve41 26 . No floating-point arithmetic is used.

The computational Lean certificates depend on Lean.ofReduceBool and
Lean.trustCompiler (native_decide); all uniform algebraic/interval
lemmas use only propext, Classical.choice, Quot.sound. This distinction
is deliberate. None of these checks imposes an upper bound on a
hypothetical c in the original problem.

## 3. Concrete Padé and Wronskian for arbitrary prime exponent

Using the canonical integer coefficients of Stage 40,

    D_m(n)=m^(n+v_m(n!)),
    C_±(k)=D_m(n) * binom(n±1/m,k) * binom(2n-k,n),

define H_±(R,S)=sum C_±(k) R^k S^(n-k). Link41, Normalize41 and
Hom41 establish the exact relation of these explicit integer
coefficients to the sparse rational Padé construction (Stage 38).
For every odd prime m, odd a,x, v<=c<=v(2n+1), a^m=T mod 2^v
and x^m=T mod 2^c, Lean now proves directly

    2^c | a H_+(T-a^m,a^m) - x H_-(T-a^m,a^m).

The coefficient normalization is **proved**, not an extra
hypothesis. This replaces the quintic-only link of Stage 39.

For S nonzero, define P(U)=H_+(U-S,S), Q(U)=H_-(U-S,S). The formal
integer Wronskian identity (GenWronskian41.lean) is

    m U(P'Q-PQ') - PQ = -C_+(n) C_-(n) (U-S)^(2n).

If d divides all coefficients in both rows and g divides P(T) and
Q(T), then d*g divides C_+(n) C_-(n) (T-S)^(2n).
This is now verified for **all prime m**, not only m=5.

## 4. General prime valuation and exact common coefficient criterion

For a distinct prime p with p^2>mn+1, n>=1, let z be the inverse
of m modulo p, 0<z<p. The inverse exists (Inverse41.lean). Write
r=n mod p, l=k mod p. Then the valuation of C_±(k) equals

    carry(p,r,l) + 1[(r±z) mod p < l],

where carry(p,r,l)=1 exactly when either l<=r and p+l<=2r,
or l>r and l<=2r. This is the carry from the residue
binomial factor (Residue39.lean). In particular at k=n the carry is zero.

The exact common prime content criterion (Content41.lean) is

    p | every C_+(k) and C_-(k)
    iff z<=r and p-z<=r.

The two top coefficient valuations are 1[p-z<=r] and 1[z<=r].
Combining with the Wronskian bound, if p does not divide R,
the exponent of p in gcd(H_+(R,S),H_-(R,S)) is at most

    1[z<=r or p-z<=r].

All statements just listed are kernel-checked for arbitrary prime m
in Content41, Cap41 and Inverse41, so they apply equally to m=7.
The exclusions p=m, p^2<=mn+1, and p|R must be treated separately;
this does not give a new uniform archimedean height bound by itself.

## 5. Asymmetric Padé: rigorous construction and diagnostics

Rect41.lean generalizes the node set to

    {m j: 0<=j<=a} union {m j+1: 0<=j<=b}.

It has a+b+2 distinct nodes for any m>=2. Barycentric moment
cancellation gives rational polynomials A,B of degrees at most
a,b, with the exact order

    ord_(T=1) (A(T^m)-T B(T^m)) = a+b+1.

No spectral, analytic, or hypergeometric assumption is needed.

For the concrete coefficient diagnostics, use the shifted
polynomials in Z=U-1, with coefficients

    A_k = D_m(N) binom(b+1/m,k) binom(a+b-k,b),
    B_k = D_m(N) binom(a-1/m,k) binom(a+b-k,a),
    N=max(a,b).

They can be signed if the degrees differ. Here is the classical
identification (not yet formalized in Rect41). Write delta=1/m.
In U, before shifting, the left coefficients are
binom(b+delta,j)binom(a-delta,a-j); the right coefficients are
binom(a-delta,j)binom(b+delta,b-j). Let

    K = product_{l=1}^a (ml-1) * product_{l=1}^b (ml+1).

The barycentric denominator at mj is the same-row factor
m^a j! (-1)^(a-j)(a-j)! times the cross-row factor
product_{k=0}^b (m(j-k)-1).
Multiplying the left coefficient by this denominator gives
(-1)^(a+b+1) K: the first binomial's numerator covers
l=b-j+1,...,b in the progression ml+1; the cross factor,
after extracting (-1)^(b+1), covers l=-j,...,b-j.
Their union is l=-j,...,b. The negative indices contribute
(-1)^j product_{l=1}^j(ml-1), and l=0 contributes 1.
The second binomial covers l=j+1,...,a in ml-1.
This accounts for every factor of K and the sign. Interchanging
the roles and signs gives (-1)^(a+b) K on the right, with the
extra minus sign at l=0. Thus the difference is exactly a
nonzero scalar times the sparse polynomial in Rect41.

Finally expanding U=1+Z and applying finite Vandermonde,
the coefficient of Z^k on the left is
binom(b+delta,k) binom(a+b-k,a-k), as stated; the right
identity follows by interchanging a,b and the sign. Scaling
by D_m(N) gives integer values: for a prime m every other
prime-power factor of k! is covered by the numerator progression,
including signed factors, and D_m(N) covers the m-part.
check_rect41.py independently compares the two constructions
with exact rational arithmetic for all 676 cases 0<=a,b<=12 and
m in {3,5,7,11} (all passed).

asym41.py computes exact integer evaluated coefficients and exact odd
gcd, then uses a floating-point logarithm for the score
log_2(max(|P|,|Q|)/g_odd)/(v*(a+b+1)).
It tests a finite rectangular grid at N=100,300,1000 and six
anchor/target choices. It is not a uniform height certificate.

For m=5 at anchor 449/357, target -3, the best tested score at
N=1000 is 0.8570847294 at (a,b)=(1000,1000), above the required
43/55=0.7818... . For m=7 at anchor 1/1, target +9, the best
tested score at N=1000 is 1.0493581952 at (1000,1000), above
89/105=0.8476... . Some small non-diagonal choices improve the
score slightly but no decisive improvement arose in the grid.
This does not prove that no asymmetric approximants can work.

## 6. Next decisive objective

The finite range is very large, but remains finite. An unconditional
unbounded exclusion requires a fundamentally uniform estimate, e.g.
an effective irrationality bound for these particular 2-adic roots,
or a new restriction coupling the original p^d with the residue
and power of 3. Merely extending the Newton sieve cannot prove
the whole problem. A result implying a finite effective upper
bound below the certified ranges would immediately make this
sieve decisive. Do not claim #850 solved.
