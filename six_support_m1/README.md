# Rank six: squarefree gap and a linear left endpoint

Partial, unbounded exclusion for Erdős problem 850, complementary to [Stage 101](../stage101/README_ETAPA101.md). This is **not** a resolution of the rank-six case. The arithmetic argument below assumes the indicated support pattern; obtaining that pattern from rank six uses Stage 101.

## Theorem

Suppose two positive triples have equal supports in corresponding positions, the union of supports has exactly six primes, the six entries are multiplicatively independent, and their gap is the radical (R) of either triple (equivalently (m=1)). Assume the residue-6 start is twice an odd prime. There is no such match.

We use the previously established prime-power exclusion (each position has at least two distinct primes) and the [crossed reciprocity reduction](../RECIPROCITY.md). The squarefree even gap has 2-adic valuation one, so the two starts can be named (X\equiv6\pmod8), (Y\equiv0\pmod8). Write
$
 X=2r,quad Y=2^{u+1}r^b,quad
 X+2=2^{v+1}B^c C^d,quad Y+2=2B^e C^f,
$
$
 X+1=s^i t^j,quad Y+1=s^k t^l.
$
Here (r,B,C,s,t) are distinct odd primes, (u,v\ge2), and all displayed exponents are positive. Indeed the center has at least two distinct odd primes; Stage 101's endpoint independence (or its explicit rank-six hypothesis) forces the other endpoint to have two odd primes, as the first endpoint has only one. Alternatively, the theorem may be read directly under this support pattern, without invoking Stage 101. Reciprocity gives (r\equiv3\pmod4) and (b) odd. The gap condition is
$
 Y-X=2rBCst,qquad 2^u r^{b-1}-1=BCst.
$
The right endpoint gives (BC\le(r+1)/4); the center gives (st\le2r+1). If (b\ge3), then
$
 4r^2-1\le2^u r^{b-1}-1=BCst\le(r+1)(2r+1)/4,
$
which is impossible for (r\ge3). Consequently (b=1), and
$
 2^u-1=BCst. \tag{1}
$
The prime (r) is not 3: otherwise (X+1=7) contradicts the support condition. Exactly one of the three positions is divisible by 3. Hence (3\mid BCst), so (u) is even.

## Cyclotomic restriction on the exponent

For every (d>1), the integer $\Phi_d(2)$ is greater than one: each complex factor (2-\zeta) for a primitive (d)-th root of unity has modulus strictly greater than one. The identity (2^u-1=\prod_{d\mid u}\Phi_d(2)), with $\Phi_1(2)=1$, implies
$
 \tau(u)-1\le\Omega(2^u-1)=4.
$
Here (\Omega) counts prime factors with multiplicity. For even (u), this leaves only (u=2^h) with (1\le h\le4), or (u=2\ell) for an odd prime (ell). In the power-of-two case the exact factors for (h=1,2,3,4) are the initial products of 3, 5, 17, 257, all prime. Equation (1) therefore requires (u=16).

## The center contradiction

The center residues are 7 and 1 modulo 8, respectively, and for each center prime the two positive exponents cannot both exceed 1: their minimum is at most the valuation 1 of the squarefree gap. In particular they cannot both be even.

* If (u=16), the center primes must be 3 and 5, since the four primes in (1) are 3, 5, 17, 257 and only 3 and 5 together can generate 7 modulo 8.
* If (u=2\ell) and neither center prime is 3, their multiplicative orders of 2 are (ell) or (2\ell). Both primes are therefore 1 modulo (ell); hence (ell\mid2r), so (r=ell). But (4^r-1>(r+1)(2r+1)/4) for every (r\ge3), contrary to (1). For example the stronger inequality (4^n>(n+1)(2n+1)) follows by induction from (n=3).
* If (u=2\ell) and one center prime is 3, write the other as (p). Residues (p\equiv1,3\pmod8) cannot generate 7 with 3. If (p\equiv7\pmod8), the exponent of 3 must be even at both centers, impossible. Thus (p\equiv5\pmod8).

In the remaining possibility, the two center prime residues are 3 and 5; both exponents at the smaller center are odd, and both at the larger center are even. The valuation condition forces both smaller exponents to equal 1. Therefore (W=st=2r+1), and (W^2\mid Y+1). Since (Y+1=W+2rBCW), it follows that
$
 W\mid1+2rBC=WBC-(BC-1),\qquad W\mid BC-1.
$
This is impossible because (1<BC\le(r+1)/4<W).

This proves the exclusion for the stated support pattern. No bound on (r), (b), or (u) has been imposed.

## What remains

Even in the six-prime, squarefree-gap branch with a single odd prime at the left endpoint, the odd exponent at the residue-6 endpoint could be at least three. In that case the exponent at the residue-0 endpoint must be one, by the valuation of the gap. The right-single-prime orientation, odd starts, nonsquarefree gaps, arbitrary support size, and rank six in general require separate arguments.

The written proof uses a standard cyclotomic factor-count identity, not an unproved distribution assertion. The accompanying Lean file isolates the algebraic comparisons and final divisibility contradiction; it is not a formalization of the cyclotomic or reciprocity arguments.
