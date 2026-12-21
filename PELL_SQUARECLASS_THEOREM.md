# A Pell square-class obstruction for Erdős problem 850

**Priority update (21 December 2026):** The follow-up [PAIRWISE_SUPPORT_RANK.md](PAIRWISE_SUPPORT_RANK.md) identifies Størmer's 1897 theorem as an additional exact classical antecedent for the squareclass approach: fixed radical and squarefree part of the product of any two coordinates already imply uniqueness, without requiring the third radical. The new manuscript credits Størmer and develops a separate support-rank criterion. No claim of novelty for the classical squareclass separation is made.

21 December 2026 — partial result; external review and application-specific
novelty confirmation pending.

Project directed by Mateo Cebrian Fraile. ChatGPT derived the elementary
argument and implemented the experiments; an independent AI subagent reviewed
the proof and identified relevant prior work. No human peer review is claimed.

**Scope and priority.** The underlying prime-support separation for Pell
coordinates is classical in substance: it follows from primitive-divisor
theory. See Faye and Luca, *On X-coordinates of Pell equations which are
repdigits*, arXiv:1605.03756v2 (2017), section 2, especially the use of
Carmichael's primitive-divisor theorem for the Pell sequences:
https://arxiv.org/pdf/1605.03756. We give an elementary proof with no
exceptional indices, and apply it to problem 850. We have not located
this application in the problem-specific literature checked; we do not claim
priority for the underlying Pell property or guarantee novelty of the
application. This result supersedes our earlier simultaneous-integer-square
endpoint obstruction (submission HSFEDJ). It does not settle problem 850.

## Statement

Let rad(t) be the product of the distinct primes dividing a positive integer t,
with rad(1)=1. Let sf(t) denote its squarefree part, so t=sf(t)u^2.

**Theorem.** Suppose 2 <= m < n and (m^2-1)(n^2-1) is a perfect square.
Then rad(n) does not divide rad(m).

**Application to #850.** The question asks whether positive integers x<y
can satisfy rad(x+i)=rad(y+i) for i=0,1,2. Any such pair satisfies

    sf(x(x+2)) != sf(y(y+2)),
    x(x+2)y(y+2) is not a square.

Indeed, take m=x+1 and n=y+1. Equality of the middle radicals contradicts
the theorem if the product is a square. Thus y/x and (y+2)/(x+2) must
have different classes in the positive rationals modulo rational squares;
both being rational squares is impossible. No coordinatewise divisibility
assumption is needed. Equivalently, at least one endpoint prime has a
different parity of its total valuation at the two endpoints.

## Proof of theorem

If (m^2-1)(n^2-1) is a square, both factors have the same squarefree part D.
The number m^2-1 lies strictly between (m-1)^2 and m^2, so D>1.
Write m^2-Du^2=n^2-Dv^2=1 with u,v positive integers.

Let alpha=A+B sqrt(D), with A,B positive integers, be the least such
positive integer-coefficient norm-one unit greater than one. Such a unit
exists (m+u sqrt(D) is one), and the minimum exists since its A-coordinate
is a positive integer and the unit increases with A.
Every positive integer solution to this Pell equation has norm-one unit
alpha^j: for a given unit beta>1, divide by the largest power alpha^j
not exceeding beta; the quotient lies in [1,alpha), has integer coefficients
and norm one (alpha^{-1}=A-B sqrt(D)), and if greater than one its two
coefficients are positive by its positive reciprocal. Minimality forces
the quotient to be 1.

Put X_j=(alpha^j+alpha^{-j})/2. Then X_0=1, X_{-j}=X_j, the X_j are
integers, and X_j strictly increases for j>=0. We have m=X_r and n=X_s
for 1<=r<s.

### Lemma 1: common divisors

The identity X_{h+2j}=2 X_j X_{h+j}-X_h (valid for all integer indices)
shows X_{h+2j} = -X_h modulo X_j. Thus for s>r>0,

    gcd(X_r,X_s)=gcd(X_r,X_{|s-2r|}).

Iterate, always ordering the indices. Their ordinary gcd is preserved, and
their maximum strictly decreases whenever the two positive indices differ.
If one index reaches zero, the value gcd is 1. Otherwise both equal
d=gcd(r,s), and their value gcd is X_d. Consequently
gcd(X_r,X_s) belongs to {1,X_d}.

Moreover X_{2jd} = (-1)^j modulo X_d, since repeatedly subtracting 2d
reduces to X_0=1. Hence if s/d is even, X_s is coprime to X_d.

### Lemma 2: exact local valuations

For every integer W>=2, odd positive integer k, and prime p|W,

    v_p(T_k(W)) = v_p(W)+v_p(k),

where T_k is the Chebyshev polynomial defined by
T_k((z+z^{-1})/2)=(z^k+z^{-k})/2. The binomial expansion gives, for odd h,

    T_h(W)=sum_{j=0}^{(h-1)/2} binom(h,2j) W^{h-2j}(W^2-1)^j.

Write e=v_p(W)>=1. If p does not divide h, the linear-in-W term
h W(W^2-1)^((h-1)/2) has valuation e and every other term has valuation
at least 3e. This proves the formula when p does not divide h, including
p=2 for every odd h. If h=p is odd prime, the linear term has valuation
e+1; the W^p term has valuation pe>=e+2, and all other terms have
valuation at least 3e+1 because their binomial coefficients are divisible
by p. Hence the valuation is exactly e+1.

Finally use T_{ab}=T_a composed with T_b, which follows from the defining
identity. Write k=p^a h with p not dividing h when p is odd, and iterate
the preceding cases; every intermediate polynomial value still has p
as a prime factor. This proves the assertion.

### Contradiction

Assume rad(X_s) divides rad(X_r). Since X_s>=2, every prime of X_s
divides the value gcd, which is not 1. By Lemma 1 it equals X_d.
The same lemma forces k=s/d odd; since d<=r<s, k>=3.
Set W=X_d>=2. We have X_s=T_k(W), divisible by W via the odd expansion.
Every prime of X_s therefore divides W. Lemma 2 now yields

    T_k(W)/W = product_{p|W} p^{v_p(k)} <= k.

But every term of the binomial expansion is nonnegative, so
T_k(W)>=W^k. Consequently T_k(W)/W>=2^{k-1}>k for k>=3,
a contradiction. The theorem is proved.

## Fixed-support counting corollary

Fix positive radicals R_C and R_E. Consider all positive integer centers
m>=2 such that rad(m)=R_C and rad((m-1)(m+1))=R_E.
For distinct such m, the theorem shows that sf(m^2-1) must be distinct.
Each is a nontrivial squarefree divisor of R_E, so the total number of
centers is at most 2^{omega(R_E)}-1, where omega counts distinct primes.

If R_C is odd or even, all centers have the same parity. In the even-center
case, m^2-1 is odd and congruent to 3 modulo 4, so D=sf(m^2-1) is also
3 modulo 4 (the square factor is odd). Thus there must be a prime
3 modulo 4 in R_E or there are no centers. When such a prime exists,
multiplication/removal of that prime pairs the squarefree divisors of R_E
with opposite residues modulo 4, as R_E is odd. Exactly half are 3 modulo 4.
The upper bound is therefore 2^{omega(R_E)-1} in this case.

For any fixed triple of radicals (rad(x),rad(x+1),rad(x+2)), take
R_C=rad(x+1) and R_E=rad(rad(x)rad(x+2))=rad(x(x+2)).
The same explicit bound applies to the number of positive integers x
realizing that triple. This is a fixed-support counting bound, not a
global upper bound on the height of solutions.

## Reproducibility

The proof is independent of computation. Run python3 pell_squareclass_check.py
to test the gcd formula, prime-support separation, and exact local valuation
formula on finite ranges of integer Chebyshev bases using exact arithmetic.
The bases need not be fundamental Pell solutions, since the identities
hold for every integer W>=2. These checks are illustrations, not proof.

## References

- Erdős Problem 850: https://www.erdosproblems.com/850
- B. Faye and F. Luca, arXiv:1605.03756v2 (2017), section 2.
- R. D. Carmichael, "On the numerical factors of the arithmetic forms
  alpha^n +/- beta^n", Annals of Mathematics 15 (1913), 30–70.
- C. Hercher, arXiv:2506.01099 (2025), https://arxiv.org/abs/2506.01099.
- S. Chowdhury, prior problem-specific reductions and computational work:
  https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex.
