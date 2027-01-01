# Stage 72 — simultaneous multiplicative-order multipliers

2027-01-01. Successor to stage 71 (PR #167).

## Result

Within the inherited inverse, low-height b=6 sector, the 168
remaining exponent charts now have **1180 possible chart/multiplier
pairs** rather than unbounded order multipliers.

Write T=t-u, J=ad-6c, and

    h_p = ord_(p^6)(3),
    h_q = ord_q(-2).

The actual equations imply T=h_p*m and J=h_q*n, with

* m in {1,2,3,4}, gcd(m,u)=1; 36m < d-6u+e_p(m),
  where e_p(1)=e_p(2)=e_p(3)=1 and e_p(4)=2.
* n in {1,5,7,11,13}, gcd(n,6d)=1; if n>1 then 17n<d.
* h_p | p-1, using the inherited  p^6 | 3^(p-1)-1;
  h_q | (q-1)/2 and h_q | 2^(a-1)p^6-1.
* gcd(h_p,h_q) | 2^(a-1)-1.

The hypotheses gcd(t,u)=1, gcd(a,6)=1, gcd(c,d)=1,
gcd(d,6)=1, odd d, a>=3, c>0 and the stated prime/height
conditions are explicit in the final theorem; they are inherited
from the actual structural family. The p-adic divisibility
p^6 | 3^(p-1)-1 is an explicit premise, not a new unconditional
assertion about primes.

No full exponent chart is eliminated by this refinement. But on
12 charts m is forced to 1, on 8 charts n is forced to 1, and
on **two charts (u,d)=(3,83),(3,85)** both are forced to 1.
The next attack on those charts is the compatibility of the
actual order lengths with the shared-prime congruences.

## p-side: arbitrary root instead of only powers of two

Modulo P=p^6 the shifted equation gives 3^T=1.
Hence h_p divides T and is positive; Z=3^h_p>p^6, and the
shift upper bound gives 6m<d-6u<=163, so m<=27.

For 1<=m<=27 and u=3,5,...,15, set M=m^5*120.
The length-six polynomial S(x) with coefficients

    (-1)^j * m^(5-j)*(120/j!)*prod_(i<j)(u+m*i)

satisfies (1+x)^u S(x)^m=M^m modulo x^6.
PolyList72.lean proves symbolic evaluation/truncation of integer
polynomial lists; RootPoly72.lean checks all 189 exact truncated
identities and coefficient inequalities in Lean. No floating
point calculation is used. Because U=2^a<=p, the alternating
tail S(PU) is negative, with magnitude <P^6/2.

From Z^m(1+PU)^u=1+2^c p^d we recover
P^6 | (MZ)^m-S^m. Both X=MZ and Y=S have the same nonzero
residue modulo p. The geometric quotient (X^m-Y^m)/(X-Y)
is congruent to m Y^(m-1) and is prime to p. Thus P^6|MZ-S,
and positivity gives p^36<2MZ. Raising to the m-th power
and comparing with the strict shifted upper bound gives
36m<d-6u+overheadP72(m), where overhead is m for m>=5.
Consequently 35m<163 if m>=5, a contradiction.
For m<=4 the overhead sharpens to the stated 1 or 2.

## q-side: two exact local digits

The determinant J is coprime to 6d. The actual equations imply
2^J ≡ (3q-1)^d mod q^3. Since J,d are odd, (-2)^J=1 mod q.
Thus h_q divides J and h_q,n are odd. Put Z=2^h_q and
Z+1=qA. The left equation gives q>p^6, hence 6n<d<=253 and
n<=42.

If n>1, it is coprime to 3d, and expansion to the first q digit
gives nA=3d+qB with integer B>0. The second digit gives

    q | 2nB + 9d(d-n).

This positive quantity is >=q. The explicit large-prime threshold
and d<=253 imply q<4nB, hence q^3<8n² Z. Because 8n²<p and
q>p^6, we have p^17<Z. Now Z^n=2^J<p^d gives 17n<d.
As gcd(n,6d)=1 and d<=253, only n=5,7,11,13 are possible
when n>1. QDigits72.lean and QOrder72.lean prove these steps
using standard Lean axioms only.

## Verification and scope

Seven modules compiled in the existing genuine Lean 4.24.0 /
Mathlib v4.24.0 environment against the actually compiled Stage70
and Stage71 dependencies. The finite polynomial identities,
coefficient bounds, and cardinalities use native_decide, with
Lean.ofReduceBool and Lean.trustCompiler printed explicitly; the
general polynomial evaluation, arbitrary power cancellation and
q-side proof use standard axioms only. No sorryAx.
check72.py verifies the 189 polynomial products independently with
exact integer arithmetic and enumerates paired72.csv / forced72.csv.

The frontier contains exponent and order-multiplier constraints,
not actual solutions. The earlier determinant DAG is not freshly
rebuilt here. No main-branch change, EPaD submission, or general
Erdős #850 closure.
