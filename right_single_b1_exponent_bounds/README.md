# Right singleton b=1: exponent bound, exact scan, and the divisor budget for a=b=1

Continuation of [PR 211](../right_single_prime_multiplier/README.md). Keep exactly six supporting primes, odd m, the right-singleton pattern with b=1, and
\[
B=PQ,\quad S=st,\quad r-1=2^uP^eQ^f,\quad
X+1=2^{v+1}r^a-1,\quad Y+1=2r-1,\quad
mBS=2^v r^{a-1}-1.
\]
Here \(P,Q,r,s,t\) are distinct odd primes, \(u,v\ge2,\ r=1\bmod4\), \(X+1\equiv7,\ Y+1\equiv1\bmod8\), and both centers have exactly primes s,t. Thus \(B\le(r-1)/4\), \(S\le2r-1\), and \(r\ge4\cdot3\cdot5+1=61\). No assumption is made about external 5.

## 1. Exclude the exact resonance and bound a (all multipliers)

Since \(2r\equiv1\bmod S\) and \(2^{v+1}r^a\equiv1\bmod S\),
\[
 S\mid2^{|v+1-a|}-1\quad (a\ne v+1). \tag{1}
\]
Indeed if \(v+1\ge a\), compare \(2^{v+1-a}(2r)^a\) to 1; otherwise multiply \(2^{v+1}r^a\equiv1\) by \(2^{a-v-1}\).

The missing resonance \(a=v+1\) is **impossible**, not merely outside the bound: in that case \(X+1=(2r)^a-1\), \(Y+1=2r-1\); Bang–Zsigmondy supplies a primitive prime of \((2r)^a-1\) not dividing \(2r-1\). The exceptions do not apply: \(2r+1\) is odd greater than 1, and \(2r\ne2\). This contradicts equal center radicals. Classical source: [Zsigmondy (1892)](https://doi.org/10.1007/BF01692444), see also [Glasby et al.](https://research-repository.uwa.edu.au/files/21535004/Glasby_et_al_2017_PRIMITIVE_PRIME_DIVISORS_AND_THE_nTH_CYCLOTOMIC_POLYNOMIAL.pdf#page=2).

For \(a\ge2\) put \(T=2^{|v+1-a|}>1,\ N=2^vr^{a-1}>T\) (use \(r>2\)). Then
\[
 m\ \ge\frac{4(N-1)}{(r-1)(T-1)}
 >\frac{4N}{(r-1)T}
 > 2^{v+2-|v+1-a|}r^{a-2}.
\]
In the range \(a\le v\) the exponent of 2 on the right is \(a+1\), and for \(a\ge v+2\) it is \(2v+3-a\ge7-a\). For all \(a\ge3\), this proves
\[
 \boxed{m>32(r/2)^{a-2}\ge 16r\ge976.} \tag{2}
\]
In particular a grows at most logarithmically in any imposed upper limit on m. For \(a=2\) we recover \(m>8\).

## 2. Exact finite parameter bounds for a≥2

### a=2

Set \(W=(r-1)/B=2^uP^{e-1}Q^{f-1}\ge4\),
\(k=(2^{v-1}-1)/S\ge1\), and \(H=(2r-1)/S\ge1\).
The gap equation becomes
\[
 mB=2rk+H,\quad
 L=m-2Wk\ge1,\quad H=LB-2k,
\]
where L is odd. Using \(HS=2WB+1\), we have the exact factorization
\[
 \boxed{(LB-2k)(LS-2W)=4Wk+L.} \tag{3}
\]
Put \(J=LS-2W\); equation (3) makes J positive. Since \(4Wk+L=2m-L<2m\), \(H,J<2m\). Consequently
\[
  W<m/2,\qquad k<m/8,\qquad
  B=(H+2k)/L<9m/4,\qquad
  S=(J+2W)/L,
\]
and
\[
 Y+1=2WB+1<9m^2/4+1,\qquad
 2^{v-1}=1+kS<1+m^2/4+m. \tag{4}
\]
The latter follows by \(kJ<m^2/4,\ 2Wk<m,\ L\ge1\).
Thus each fixed m has explicit finite center search bounds; (3) also gives an alternative divisor-pair enumeration.

### a≥3

By (2), \(a\) is bounded by \(32(61/2)^{a-2}<m\); \(Y+1=2r-1<m/8\).
If \(v\ge a\), set \(E=v+1-a>0,\ k=(2^E-1)/S\). The exact relation is
\[
 mB=k(2r)^{a-1}+\frac{(2r)^{a-1}-1}{S}.
\]
In particular
\[
 kS<\frac{mBS}{(2r)^{a-1}}
 \le\frac{m(r-1)(2r-1)}{4(2r)^{a-1}}<m/8,
 \qquad 2^E<1+m/8. \tag{5}
\]
If \(v\le a-2\), then \(E=a-v-1\le a-3\) and (1) still holds. These are explicit finite bounds for every fixed m.

## 3. Exact certificate for all a≥2 and m≤10^9

Take \(M=10^9\). From (4), for a=2, \(1\le v-1\le57\); for \(a\ge3\), (2) gives \(3\le a\le7\), and (5) or the negative-exponent case gives \(1\le E\le26\).
For each exponent E in the applicable ranges, factor \(2^E-1\) by exact trial division, enumerate all unordered pairs s,t of distinct odd prime factors and thus S=st, and enumerate all \(y=s^it^j\) with \(i,j\ge1\) under the relevant \(Y+1\) bound. For a=2, also use \(8(2^{v-1}-1)/S<M\). Then test \(y\equiv1\bmod8\), \(r=(y+1)/2\ge61\), and whether \(2^{v+1}r^a-1\) has exactly the same two prime factors (divide repeatedly by s,t; require that both occur and residual 1).
No primality or left-support filtering at r is needed: this deliberately tests a larger set.

Independent integer scans initially gave:

| case | center-pair instances | y values tested | after residue and lower bound | matching centers |
|---|---:|---:|---:|---:|
| a=2 | 198 | 19,595 | 6,971 | 0 |
| a≥3 | 376 | 10,990 | 3,449 | 0 |

Reproducible dependency-free Python checker: `audit.py`; exact constants and algebra checks in `ExponentBounds.lean`. **This excludes the entire b=1, a≥2 branch for odd m≤10^9**, not all a=b=1 cases, nor larger m.

## 4. a=b=1: all large prime factors of v must come from m−1 data

By PR 211, \(4\mid v\) and
\[
 mBS=2^v-1.
\]
The prime 3 belongs to the four-prime product BS (r≠3).
We prove the following unbounded restriction:
\[
 \boxed{\ell>5,\ \ell\mid v,\ \ell\text{ prime}
 \quad\Longrightarrow\quad
 \exists p\mid m,\ p\text{ prime},\ p\equiv1\bmod\ell.} \tag{6}
\]
Otherwise every primitive divisor for an order \(d\mid v\) divisible by \(\ell\) is 1 modulo \(\ell\), hence belongs to BS rather than m. At most three such primes can exist because 3 divides BS. Write \(v=2^w\ell^j n\), \(w\ge2,\ j\ge1,\ n\) odd and coprime to \(\ell\). The orders in question number \((w+1)j\tau(n)\); none equals 6. Bang–Zsigmondy supplies distinct primes for all of them. Thus this integer is exactly three, forcing \(w=2,j=1,n=1\), hence \(v=4\ell\). All three primes in BS other than 3 are then 1 modulo \(\ell\); 5 cannot be supporting since \(r\ne5\) and \(5\not\equiv1\bmod\ell\). But 5 divides \(2^v-1\), hence is external. In particular \(Y+1\equiv2\) or \(3\bmod5\), since the three consecutive Y positions avoid zero modulo 5. Thus Y+1 is nonsquare.

If 3 were a center prime, the second center prime would be 5 or 7 modulo 8 to generate \(X+1\equiv7\bmod8\); in either case their two residues are independent, and \(Y+1\equiv1\bmod8\) forces both exponents even: impossible. Thus 3 is left; both center primes and the other left prime C are 1 modulo \(\ell\). From \(2r-1=Y+1\) obtain \(r\equiv1\bmod\ell\), whereas \(r-1=2^u3^eC^f\) cannot be divisible by \(\ell>5\). Contradiction.

Equivalently \(\operatorname{rad}(v)\mid 30\prod_{p\mid m}(p-1)\) after interpreting the right hand side literally. Bang–Zsigmondy also gives \(\tau(v)\le6+\omega(m)\), since \(2^v-1=mBS\) has at most \(4+\omega(m)\) distinct primes. For every fixed m the candidate exponents v therefore form an explicitly finite set, although this set can be very large. For fixed v, the remaining center equations are S-unit equations:
\[
 \frac{X+1}{2^v-1}-\frac{2^v(Y+1)}{2^v-1}=1,
\]
where both signed terms have numerator and denominator supported on 2 and the primes of \(2^v-1\). The classical effective S-unit theory supplies an in-principle finite algorithm; see [Sage S-unit solver documentation](https://passagemath.org/docs/latest/html/en/reference/number_fields/sage/rings/number_field/S_unit_solver.html), which also distinguishes exponent-bounded searches. **We do not claim to have executed that S-unit computation.**

## 5. Single odd prime-power part v=4ℓ^j (ℓ>5): force a new Wieferich prime

This result does not require m bounded. Every prime of \(2^v-1\) other than 3 and 5 is 1 modulo \(\ell\) (all other possible orders contain \(\ell\)). Moreover the valuations of 3 and 5 are exactly one, by LTE at 2²−1 and 2⁴−1 and \(\gcd(v,15)=1\).

If neither 3 nor 5 is at the center, both center primes are 1 modulo \(\ell\); hence \(r\equiv1\bmod\ell\) as above. The left primes are 3,5 or 1 modulo \(\ell\), so neither equals \(\ell>5\): contradiction. Consequently a center prime is \(q=3\) or \(5\). The other prime t must have residue 5 or 7 (if q=3), or 3 or 7 (if q=5), modulo 8. In all cases the center residues are independent and Y+1 is a square. If t has residue 7, the exponent at q in X+1 is even too, contradicting valuation one at q in the gap. If q,t have residues 3,5 in either order, both exponents in X+1 are odd; the q exponent is exactly one, as the Y exponent is positive even. If t also equals 3 or 5, its exponent is one, forcing \(X+1=15\), impossible. So \(t\ne3,5\), \(t\equiv1\bmod\ell\): in particular \(t\nmid v\). The exponent of t in X+1 must be an odd integer at least 3, since otherwise \(X+1=qt=S\le2^v-1\) would contradict its formula. Its exponent in Y+1 is even at least 2. Therefore \(t^2\mid 2^v-1\), so \(t\mid m\). Since t does not divide v, LTE (or compare the order modulo t² with \(\varphi(t^2)=t(t-1)\)) implies \(t^2\mid2^{t-1}-1\): t is a base-2 Wieferich prime.

Neither 3511 (7 modulo 8) nor 1093 can serve. The latter's exact order for 2 is 364=4·7·13, which cannot divide \(4\ell^j\) for any prime \(\ell\). The order is verified by \(2^{364}\equiv1\) and nonidentity at 182,52,28 modulo 1093 (see Lean checks). Thus the forced t is different from both classical Wieferich primes. By the published [Dorais–Klyve 2011 search](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html), \(t\ge6.7\cdot10^{15}\); the [PrimeGrid completed distributed search report, Dec. 29 2022](https://www.primegrid.com/forum_thread.php?id=10037&menu=left) raises the computational bound to \(2^{64}\). These are external computational inputs, not verified here. In particular, conditional on that published computation, \(m\ge t>2^{64}\) and \(2r-1\ge q^2t^2>9\cdot2^{128}\).

Also 5 cannot be external in this family: if 5 is external, the center must contain 3 (the previous argument requires 3 or 5) and Y+1 is a square, while Y+1 modulo 5 is a nonresidue. Thus **every match in this exponent family requires 5 in the support and a new Wieferich prime in the center that divides m.**

## 6. Close the equal-exponent branch with at most two distinct multiplier primes below the published Wieferich search bound

Assume a=b=1 and \(\omega(m)\le2\). The divisor budget in (6) gives \(\tau(v)\le8\); since \(4\mid v\), either v is a power of 2 (excluded for every m in PR 211, section 2.1), or \(v=4\ell\) or \(8\ell\) for an odd prime \(\ell\). For \(8\ell\) with \(\ell\ne3\), the seven nontrivial divisors of v all have primitive primes, contradicting \(\omega(mBS)\le6\). If v=24 instead,
\[
 2^{24}-1=3^2\cdot5\cdot7\cdot13\cdot17\cdot241.
\]
Of these six primes exactly four are in BS, including 3. Thus m contains the two omitted primes and 3 itself, contradicting \(\omega(m)\le2\).

For \(v=4\ell,\ell>5\), section 5 forces \(m\) to be divisible by a new Wieferich prime; the peer-reviewed Dorais–Klyve bound alone rules this out for \(m\le10^9\). The larger PrimeGrid computation gives the stronger bound referred to above. For v=12, m=3 was excluded by PR 211. It remains to rule out v=20 without any bound on m.

### Exact v=20 obstruction

Here \(2^{20}-1=3\cdot5^2\cdot11\cdot31\cdot41=1048575\). The four-prime support BS contains 3 and omits exactly one of the other four primes.

* If 5 is omitted, m=25; 5 is external. As in section 4, Y+1 must be nonsquare modulo 5 and 3 cannot be at the center. The pair 11,41 cannot generate 7 modulo 8, the pair 11,31 forces Y+1 to be a square, and the pair 31,41 forces \(Y+1\equiv1\bmod5\), also impossible for external 5.
* If 5 is supporting, \(m=5q\) for one of \(q=11,31,41\). All center primes except 5 have gap valuation one, while 5 has valuation two. If 3 is at the center, the only possible companion is 5: residue 7 (31) would force both exponents of 3 even, and residues 3 or 1 cannot generate 7 with 3. In the 3,5 pair X+1 has odd exponents and Y+1 even exponents, so \(X+1=3\cdot5^d\), \(Y+1=25\cdot3^{2h}\), \(d\ge3\) odd. Indeed \(d=1\) gives 15, and if \(d\ge3\) the Y exponent at 5 must be two. Via \(X+1=2^{20}(Y+1)+1048575\), division by 75 gives
\[
 5^{d-2}=2^{20}3^{2h-1}+13981,
\]
 impossible modulo 5 (right side 3 or 4).
* Thus 3 is left. If 5 is at the center with 11, the same valuation argument forces \(X+1=11\cdot5^d,\ Y+1=25\cdot11^{2h}\), \(d\ge3\). Dividing by 275 yields \(5^{d-2}=2^{20}11^{2h-1}+3813\), impossible modulo 5. If 5 is at the center with 31, X+1 has the exponent of 5 positive even and that of 31 odd; Y+1 has both even. Therefore \(X+1=31\cdot5^{2k}\), \(Y+1=25\cdot31^{2h}\), with \(k\ge2\) since \(775<2^{20}-1\). Dividing by 775 yields \(5^{2k-2}=2^{20}31^{2h-1}+1353\), again impossible modulo 5. The pair 5,41 cannot generate 7 modulo 8.
* Finally, 3 and 5 are both on the left. The only possible center pair is 31,41: 11,41 does not generate 7, and 11,31 forces both exponents at 11 even against its gap valuation one. Here \(X+1=31\cdot41^j\), \(Y+1=31^{2h}\cdot41\), since j=1 would make X+1 too small and the gap valuation at 41 is one. But \(Y+1\equiv2\bmod3\), hence \(2r=Y+2\equiv0\bmod3\), contrary to r distinct from 3.

This completes the proof for v=20.

**Combined theorem:** under the stated rank-six reductions, the right-singleton \(b=1\) branch has no solution with odd \(m\le10^9\) and at most two distinct prime divisors. For \(a\ge2\) there is no restriction on the number of multiplier primes in this range. For \(a=b=1\), the proof of the bound uses the externally published Wieferich computation for \(v=4\ell\), \(\ell>5\); other cases are elementary. Larger m, or a=b=1 with at least three distinct multiplier primes, remain open.

## Scope

All reductions concern only the odd-m, six-support, right-singleton b=1 branch. The equal-exponent branch with composite m and multiple possible odd-prime divisors of v remains open; a≥2 beyond the certified multiplier range also remains open. Larger support and other branches are untouched. Selected elementary steps are checked in Lean; the written structural proofs and external cited results are not all kernel-formalized.
