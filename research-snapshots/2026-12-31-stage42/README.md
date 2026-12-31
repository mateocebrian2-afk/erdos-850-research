# Stage 42 — Effective upper bound for c in the quintic and septic branches

Author: Mateo Cebrián Fraile — AI-assisted mathematical research (ChatGPT).
Date: 2026-12-31. Builds on merged Stage 41 (PR #139).

**Status:** An explicit, absolute upper bound on the exponents d and c in
the u=5,7 families follows from two published superelliptic estimates.
The numeric specialization and the original-equation reduction are
checked in Lean. In addition, the subcases u|d are excluded by Bennett's
theorem, and an elementary squared-gap argument handles the matched
even-exponent class. The effective upper bound is far too large to
reach by the Stage 41 sieve. **Neither u=5 nor u=7 is completely closed.**
The general Erdős #850 problem is not solved.

## 1. The effective bound

For positive integers with u in {5,7}, d>=3, p odd and p>=3, q>=1,
suppose

    2^c p^d + 1 = 3^t q^u.

Write r=t mod u, h=floor(t/u), Y=3^h q. Then exactly

    f(Y)=3^r Y^u-1=2^c p^d.

Apply A. Bérczes, Y. Bugeaud, K. Győry, J. Mello, A. Ostafe and
M. Sha, *Explicit bounds for the solutions of superelliptic equations over
number fields*, [arXiv:2310.09704](https://arxiv.org/abs/2310.09704),
Theorem 2.2 and Proposition 4.3.

Choose K=Q, S={infinite place, place above 2}, O_S=Z[1/2].
The paper's parameters are n=u, s=2, [K:Q]=1, |D_K|=1,
P_S=Q_S=2, H(f)=3^r, and beta=2^c has S-norm 1.
Here p is a nonzero nonunit of O_S, since it is an odd integer >=3.
The polynomial has u distinct roots: its derivative is u*3^r*X^(u-1)
and zero is not a root. Thus all root multiplicities equal one,
the LeVeque condition holds for d>=3, and Proposition 4.3 applies.
The log-star factors are one. This detail (S-norm rather than ordinary
height) removes all dependence on c from the external estimates.

Set

    C(u,r)=4^(24u^2) (20u^2)^(76u) (3^r)^(12u) 2^(u^2).
    H(u,r,d)=(12u)^(28d^3u^3) (3^r)^(8d^2u^3) 2^(3d^2u^2).

The cited bounds are d<=2 C log C and log Y<=H.
For r<u<=7, we may use the four estimates for C

    4^(24u^2) <= 2^2352,
    (20u^2)^(76u) <= 2^5320,
    (3^r)^(12u) <= 2^840,
    2^(u^2) <= 2^49.

Thus C<=2^8561<=2^9000, log C<=2^14, and

    d<=2^9015.

Similarly,

    H <= 2^(67228d^3 + 27440d^2 + 147d^2)
      <= 2^(100000d^3).

Since 2^c <= 3^r Y^u, c log 2 <= r log 3+u log Y.
Using log 2>1/2, log 3<=2, and 2^(100000d^3)>=1 gives

    c <= 64 * 2^(100000d^3).

For c>0, take logarithms, plug in d<=2^9015, and use
100000<2^17 and 6+2^27062<2^28000 to obtain

    log c < 2^28000 log 2,
    equivalently c < 2^(2^28000).

The constants are deliberately rounded upward; no numerical estimate
uses floating point. This is a genuine effective bound in the original
system, independent of p,q,t,a,b,c. In fact it uses only the second
equation and is valid beyond the descending region. The same method
gives effective bounds for every fixed u>=2 (here d>=3), but this
snapshot specializes only u=5,7.

In Lean, SuperellipticInputs is a proposition passed as an explicit
argument: it states exactly the two specialized external estimates.
We have NOT formalized the underlying published results on superelliptic
equations or the theory of S-integers in Lean. All subsequent arithmetic,
logarithmic bounds and the reduction from the original equation are
kernel-checked, including effectiveUniform; the literature proposition
is not added as an axiom. The mathematical bound is unconditional
using the cited results, not a fully internal proof in Lean.

## 2. Complete subcase: u divides d

If u|d, put j=d/u, s=c mod u, X=2^(floor(c/u)) p^j.
The same exact decomposition gives

    2^s X^u +1=3^r Y^u, X>1, Y>1.

Apply M. A. Bennett, *Products of consecutive integers*, Bull. London
Math. Soc. 36 (2004), 683–694, Theorem 1.2
([author's PDF](https://personal.math.ubc.ca/~bennett/B-BLMS.pdf)).
For unequal coefficients the product of the two coefficients is 2,3-smooth;
the only nontrivial positive-base exception listed by Bennett has
exponent 3 (and even that exception has one base equal to one).
Order the coefficients, swapping X,Y and the sign as necessary.
If the coefficients are equal, the equation forces the common
coefficient to be 1, but distinct positive u-th powers with bases >1
cannot differ by 1. Thus no solutions for u>=5.

Bennett42.lean encodes the specialized corollary as an explicit
hypothesis, Bennett23, then proves excludeMultiple. It does not
formalize Bennett's theorem itself. This eliminates d divisible by 5
when u=5 and d divisible by 7 when u=7.

## 3. Fully elementary gap argument

For integers p>0, A>=0, B>0, p|A and p|B, if A^2>B^2 then
A-B>=p, so A^2-B^2 >= pB. The cubic analogue yields A^3-B^3>=pB^2.
Gap42.lean proves both exact gap inequalities.

Suppose 2W^2+1=N^2(2X^2+1)^u, with p>=101, p|W, p|X,
X>=N>=1, W>=0. For u=5 and u=7 respectively use

    P5=32X^5+40X^3+15X,
    R5=80X^4+95X^2+32;
    P7=128X^7+224X^5+140X^3+35X,
    R7=560X^6+952X^4+567X^2+128.

Exact identities:

    (8W)^2-(NP5)^2=N^2 R5-32,
    (16W)^2-(NP7)^2=N^2 R7-128.

Both differences are strictly positive. Each left-hand side is a
squared gap between multiples of p. On the other hand R5<=207X^4,
R7<=2207X^6, and the leading terms give P5>=32X^5,
P7>=128X^7. From N<=X and p>=101, both upper bounds are strictly
smaller than pNPu, contradicting squareGap. The identities, signs,
divisibilities and inequalities are all proved in Lean (square5,
square7).

SquareLink42.lean links the gap to the original equations
2^(2A+1)p^(2B)+1=3q and
2^(2C+1)p^(2D)+1=3^(u+2T)q^u.
Use X=2^A p^B, W=2^C p^D, N=3^T.
The condition 3^(u+2T)<q and 3q=2X^2+1 imply N<=X.
The hypotheses on parity themselves are derived by oddTwoExponent and
oddT: a and c are odd if b,d are even and t>0 (a square plus one
cannot be divisible by 3); if a,c>=2, the original equations force
q=3 mod 4 and t odd. With t>=u, the required T=(t-u)/2 is natural.
The theorem excludeEvenOriginal therefore directly excludes all
even d for even b, a,c>=2, b,d>=2, p>=101, t>=u, 3^t<q,
and u in {5,7}. This exclusion uses no external literature theorem.

Remaining42.lean combines these results in descendingResidual:
under its explicit original-system and two literature hypotheses,
d is odd, u does not divide d, d<=2^9015 and
log c < 2^28000 log 2.

## 4. What is still missing

Stage 41 excluded c<=268435456 (u=5) and c<=402653184 (u=7)
in its descending families, using the previous height and lower-bound
hypotheses. The new upper bound 2^(2^28000) does not overlap those
ranges, and brute force up to it is infeasible.

The next goal is an effective *reduction* of the enormous cap, not
another small extension of the modular sieve. Exploit the original
first equation and p^d simultaneously, concentrating on the odd d
subcase with gcd(d,u)=1; the elementary gap may also support additional
matched perfect-power subcases. A direct quantitative reduction
(e.g. tailored logarithmic forms followed by lattice or continued-fraction
reduction) would be more meaningful than merely increasing the previous
finite sieve.

## Verification

Lean 4.24.0, mathlib 4.24.0. Compile using the previous Stage 41
dependency directories in LEAN_PATH, with the current directory first:
Effective42 imports Reduction41; Bennett42 and Gap42 use Mathlib.Tactic;
SquareLink42 imports Gap42; Remaining42 imports the three components.
No sorry or new axioms in these five modules.
The external theorem hypotheses are explicitly marked in the statements.
