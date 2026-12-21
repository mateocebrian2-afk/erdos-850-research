# A fixed-support uniqueness criterion for Erdős problem 850
21 December 2026 — partial result; external review and application-specific
novelty confirmation pending.

Project directed by Mateo Cebrian Fraile; argument, code and first review
performed using ChatGPT and an independent AI reviewer.

**Priority and scope.** The Pell lemma underlying this work is a classical
consequence of Størmer's theorem (1897), not a new Pell result. The AI reviewer
identified the exact antecedent: Martin Klazar, *Størmer's solution of the unit
equation x-y=1* (2010), Theorem 2 and its proof,
https://kam.mff.cuni.cz/~klazar/stormer.pdf. The proof below applies that theorem
to pairs of coordinates. The contribution proposed for review is the
problem-specific synthesis with Legendre-symbol and 2-primary congruence
matrices, a fixed-support rank criterion including the modulo-8 coupling,
and its reproducible illustration. Generic S-unit modular sieves are
established methods; absolute priority for this particular application is
not claimed. We do not solve the full problem.

## 1. Classical squareclass separation, all pairs of coordinates

Write rad(N) for the product of the distinct primes dividing N and sf(N) for
its squarefree part; equivalently the latter records exponents modulo 2.
Write [u] for the squareclass of a positive rational u, identifying it with
its finite prime-exponent parity vector.

Størmer's theorem states that for a nonsquare positive integer d, any positive
integer solution z,w to z^2-dw^2=1 with all prime factors of w dividing d
is the fundamental (least positive) solution.

**Lemma (consequence of Størmer).** Let 2<=m<n. If
sf(m^2-1)=sf(n^2-1), then rad(n^2-1) does not divide rad(m^2-1).

Proof. Set d=product over p|n^2-1 of p^epsilon, where epsilon=1 for odd
valuation and epsilon=2 for positive even valuation. Then n^2-1=d w^2
and rad(w)|rad(d). The integer d is nonsquare since n^2-1 is nonsquare.
If rad(n^2-1)|rad(m^2-1) and the squarefree parts are equal, every prime
of d occurs in m^2-1 to at least the exponent appearing in d, with the
same parity. Every other prime in m^2-1 has even valuation. Consequently
m^2-1=d u^2 for positive integer u. This contradicts n being fundamental.

Let S_i be the set of primes dividing x+i, for i=0,1,2. Suppose y>x
has the same three sets (the hypothesized #850 collision).
For the pair (0,2) apply the lemma with m=x+1,n=y+1. For (i,i+1),
i=0,1, use m=2(x+i)+1,n=2(y+i)+1, since
m^2-1=4(x+i)(x+i+1) and similarly for n. In every case the radical
of m^2-1 equals the radical of n^2-1 (including the factor 4).
Therefore, for every distinct i,j,

    sf((x+i)(x+j)) != sf((y+i)(y+j)).

Equivalently the three classes [(y+i)/(x+i)] are pairwise distinct.
In particular, at most one individual quotient can be a rational square.
This fact uses only the Størmer argument and is not claimed new.

For fixed support triple S=(S_0,S_1,S_2), each of the three pair-product
squareclass maps is injective on the set of positive starts realizing S.
We now bound the cardinality of this set by restricting the image of
each pair map using congruences.

## 2. Legendre rank criterion

All vector spaces in this section are over F_2. For each coordinate i,
let V_i=F_2^{S_i}, with one coordinate for each prime in S_i.
The exponent parity vector v_i of x+i lies in V_i.

For each odd prime q in S_j, j!=i, q cannot be in S_i, since |i-j|<=2.
Define a row of A_i by the entries chi_q(p), p in S_i, where chi_q(a)=0
if (a/q)=1 and 1 if (a/q)=-1. Then

    A_i v_i = b_i,

with corresponding right side chi_q(i-j). Indeed x+i = i-j mod q
and its square factor is a unit modulo q. Thus for any two starts
realizing the pattern, the difference vectors w_i lie in K_i=ker A_i.
Inconsistent affine equations imply there are no starts.

Use the direct sum V_0 ⊕ V_1 ⊕ V_2 even if the prime 2 belongs to both
endpoints, and put H=K_0 ⊕ K_1 ⊕ K_2 initially.

If 2 is in S_1, every start x is odd, so S_0 and S_2 consist of odd primes.
For an endpoint parity vector v, define a(v) as the sum of its bits at
primes 3 mod4, and b(v) the sum at primes 3 or 5 mod8. These are the
two quadratic characters of the product modulo 8, since odd squares
are 1 modulo 8. The four possible residues x modulo 8 give
a(v_0)+a(v_2)=1 and b(v_0)+b(v_2)+a(v_0)=1, as is verified by the
table x=1,3,5,7 and x+2=3,5,7,1 modulo 8. Therefore restrict H to
the intersection with the two homogeneous linear equations

    a(w_0)+a(w_2)=0,
    b(w_0)+b(w_2)+a(w_0)=0.

For even x we impose no extra 2-adic constraints here.

For a pair i<j, project H to F_2^{S_i∪S_j} by adding the two vectors with
the same prime indices identified; shared 2 bits are added modulo 2.
Let d_ij be the dimension of this image.

**Theorem (fixed-support rank bound).** The number of positive starts
with the prescribed support triple is at most

    2^min(d_01,d_02,d_12).

If any d_ij=0 there is at most one such start, without any restriction
on its size. If there are no starts the bound is trivially true.
Otherwise choose one start x0. For every other start the difference of
the three parity vectors from those of x0 belongs to H. Each projected
pair-squareclass therefore lies in a fixed affine coset of the
corresponding image space, containing exactly 2^d_ij elements.
Section 1 proves this map is injective, so each pair gives the upper
bound 2^d_ij. The minimum follows. The all-zero pair class is impossible
because (x+i)(x+j) is nonsquare for i,j separated by 1 or 2; it can be
subtracted from an affine coset count if it is in that coset.

## 3. Stronger 2-primary exponent congruence sieve

Let e_i denote the exact prime exponent vector of x+i. For two starts with
the same supports, write z_i for their difference of exact exponent
vectors (entries may be negative). For odd q in S_j, j!=i,

    product_{p in S_i} p^{z_{i,p}} = 1 mod q.

Put q-1=2^k h with h odd. Choose a quadratic nonresidue g modulo q;
a=g^h generates the subgroup of order 2^k. For p in S_i compute
L_q(p) modulo 2^k so that a^{L_q(p)}=p^h mod q. Raising the preceding
identity to h gives

    sum_{p in S_i} L_q(p) z_{i,p}=0 mod 2^k.

This need not capture odd-primary congruences, which are not used here.
All these equations are homogeneous, integral congruences. Define
K'_i to be the parity image of their simultaneous integer solution
lattice. Reducing the equations modulo 2 recovers the Legendre rows
because a is generated from a nonresidue, so K'_i is a subspace of K_i.

**Computing K'_i.** For a row modulo 2^k reduce coefficients modulo 2^k.
While all are even, divide the row and modulus by 2, removing tautological
rows (modulo 1). Select a nonzero row of maximal remaining exponent k;
it has an odd coefficient. Normalize that coefficient to 1 using its
inverse modulo 2^k. Use this row to eliminate its pivot variable from
every other row (whose modulus divides 2^k), and normalize remaining
rows again. Repeat. Each pivot row eliminates a distinct variable.
Because at each step all remaining moduli divide the pivot modulus,
any solution of the remaining equations extends to a solution of the
earlier equations: choose the eliminated variable according to its solved
congruence, using any integer representative. Thus the original parity
image is exactly the kernel of the pivot rows reduced modulo 2:
assign any integers with the required parity to free variables, and
back-substitute, with every pivot's parity determined by its row.
No division by an even coefficient modulo an unchanged modulus is used.

Compute the bound in Section 2 with K'_i replacing K_i. The proof is
unchanged, with differences of exponent vectors giving membership in
K'_i before the modulo-8 restrictions are applied. This lifted criterion
can certify uniqueness even if a Legendre-only dimension is positive.

## 4. Experiments and interpretation

Run `python3 legendre_rank_check.py --limit 100000` (Python 3.10+).
The code first checks the classical Pell Y-coordinate separation for
integer Chebyshev bases W=2..100 and indices 1<=r<s<=50 using exact
gcd and prime stripping. It then scores the realized support patterns
for x=1..100000. Each certified dimension-zero pattern has globally at
most one positive start, not simply at most one in the tested interval.
The counts are numbers of starts tested, and uniqueness implies that
certified unique patterns cannot be repeated. The experiments do NOT
establish a height bound on arbitrary unknown collision pairs, nor
independence from every earlier exclusion (e.g. the radical size bound).
See the exact log. Remaining positive-dimensional patterns are not
evidence of actual collisions.

### Observed counts and examples

- 121,275 Pell index pairs and 400 independently brute-enumerated small
  mixed-modulus congruence systems passed the exact checks.
- With Legendre matrices and the modulo-4 endpoint constraint alone,
  the endpoint projection certifies 49,491 of the 100,000 starts.
- Taking the minimum of all three pair projection dimensions with both
  modulo-8 relations certifies 75,764; the extra modulo-8 relation
  improves the minimum dimension for zero starts in this sample.
- The 2-primary lifted criterion certifies 88,196, including 65,911 of
  the 72,189 starts with at least two distinct primes in each coordinate.
  It reduces the minimum projection dimension for 13,992 starts.
- For x=114 the supports are (2,3,19), (5,23), (2,29); the basic pair
  dimensions (01,02,12) are (2,1,1), and the lifted ones are (1,1,0).
  Thus the lift certifies global uniqueness when the basic criterion does not.
- For x=10^14 the supports are (2,5), (29,101,281,121499449),
  (2,3,89,251,746079353). Basic and lifted dimensions are all zero.
  Both example factorizations are checked by trial division and exact division
  in the experiment; this is a single explicit global uniqueness example
  beyond the previously reported height exclusion, not an interval extension.

An adversarial AI reviewer checked the completed manuscript and
implementation with no substantive objections, rechecked 1,500 small
mixed-modulus systems by exhaustive enumeration and all 2-primary logs
on odd primes below 300, and replayed the smaller full run. Human review
and priority confirmation remain pending.

## References and related work

- C. Størmer (1897), *Quelques théorèmes sur l'équation de Pell
  x^2-Dy^2=±1 et leurs applications*, Christiania Vidensk. Selskab
  Skrifter (I), No. 2. See M. Klazar (2010), Theorem 2,
  https://kam.mff.cuni.cz/~klazar/stormer.pdf.
- R. Zhang, *Equal radicals of consecutive products* (2026), Lemma 2.1,
  https://ryzfsu.github.io/papers/equal-radicals-consecutive-products.pdf,
  gives a Pell-based counting method; it also notes Erdős–Straus's earlier
  use of Pell for consecutive products. Our use of Størmer's theorem is
  classical, not a claim of novelty concerning Pell-based counting.
- Generic modular sieves for S-unit exponents: *Solving S-unit equations*,
  https://www.uvm.edu/~cvincen1/files/preprints/vincent10.pdf, section 6.
- C. Hercher, *On one of Erdős' Problems — An Efficient Search for
  Benelux Pairs*, arXiv:2506.01099 (2025).
- S. Chowdhury, prior #850 reductions:
  https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex.
- Problem #850: https://www.erdosproblems.com/850.
