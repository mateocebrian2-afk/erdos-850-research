# Radical-gap partitions: eliminate the (11,3) chart and both mixed partitions

Follow-up to [PR 198](../squarefree_partitions/README.md). In the same even, exactly-six-prime, squarefree radical-gap branch with left-single-odd-prime \(r\ne3\), write
\[
 a=\ell=2n+1\ge5\ \text{prime},\quad R=r^n,\quad U=2^h>R,\quad
 L=U-R,\ H=U+R.
\]
We have \(LH=3Cst\), \(r\equiv11\bmod12\), \(C\equiv3\bmod8\), \(s\equiv7\bmod8\), \(t\equiv1\bmod8\),
\[
 Q=(r^{2n+1}+1)/(r+1)=C^d,\quad
 X+1=s t^j=2rR^2+1,\quad Y+1=s^{2k}t=2rU^2+1,
\]
\[
 s^{2k-1}-t^{j-1}=6rC,\qquad
 (1-1/r)R^2<Q<R^2.
\]
We retain the explicit signed Ljunggren input checked against the original 1943 paper in PR 198, so \(d\) is odd, \(\ell\equiv3\bmod4\) and \(n\) odd. If \(d>1\), the right-endpoint multiplicity argument of PR 197 gives \(r+1=3\cdot2^v\), \(v\ge2\).

## 1. Modulo 7 eliminates the entire singleton-s partition

PR 198 reduced this partition to \(\ell=11,d=3,k=1,\ t<2r\). In fact a stronger obstruction works for every \(d>1\) divisible by 3. Since \(r=3\cdot2^v-1\), the cycle of \(2^v\bmod7\) shows
\[
 r\bmod7\in\{2,5,4\}.
\]
Suppose \(3\mid d\). Ljunggren's signed cube theorem (Theorem 3, 1943, pp. 18–19, [original scan](https://msleziak.com/temp/Ljunggren.pdf#page=2)) gives \(\ell\equiv5\bmod6\), since \(\ell>3\). Then \(r^\ell\equiv r^5\bmod7\) for the three nonzero residues. Computing \((r^5+1)/(r+1)\) modulo 7 gives the respective residues \(4,3,2\), with nonzero denominators. None is a cube modulo 7 (the only cubic residues are 0,1,6). But \(Q=C^d\) is a cube. Contradiction.

For the concrete pair \((\ell,d)=(11,3)\), the modulo-7 obstruction alone suffices, without any further use of the signed cube theorem. Thus the singleton-\(s\) partition is completely excluded under the preceding reductions.

More generally, all remaining right exponents satisfy \(d=1\) or \(\gcd(d,6)=1,\ d\ge5\).

## 2. First mixed partition: impossible orientation of 3

The only mixed pairings from PR 198 are \(3s\mid Ct\) and \(3t\mid Cs\), both with \(r\equiv3\bmod8,\ n\) odd, \(\ell\equiv7\bmod8\). The previous quadratic-residue argument forces \(4\mid u=2h\), so \(h\) is even. Therefore
\[
 U\equiv1\bmod3,\quad R\equiv-1\bmod3,\quad 3\mid H,\quad 3\nmid L.
\]
But \(H\equiv3\bmod8,\ L\equiv5\bmod8\). The pairing \(3s\mid Ct\) would require \(L=3s,\ H=Ct\), impossible. Only \(L=Cs,\ H=3t\) could survive, which we now eliminate.

## 3. Eliminate the remaining mixed partition

In this pairing
\[
 3t=Cs+2R,\qquad t>2R/3.
\]
Since \(j\ge3\) would give \(s t^j>8R^3/27>2rR^2+1\) for \(r\ge11,\ R\ge r^3\), we have \(j\le2\).

### Case d=1

Here \(C=Q>R^2/2\), and \(s\ge7\), hence \(t>C\) and \(t^2>2rR^2+1\). So \(j=1\). Substituting \(X+1=2(r+1)C-1=st\) into \(3t=Cs+2R\) gives
\[
 C(6(r+1)-s^2)=2Rs+3.
\]
The right side is positive, so \(s^2<6(r+1)\), whence \(s<3r\) for \(r\ge11\). But
\[
 0<2Rs+3<6rR+3<C
\]
since \(R\ge r^3\) and \(C>R^2/2\). This contradicts the displayed divisibility.

### Case d≥5: the base is fixed

Now \(r+1=3\cdot2^v\), and \(r\equiv3\bmod8\) forces \(v=2\). Thus **\(r=11\)** and \(C<R^{2/5}\).

If \(j=1\), the crossed-center identity gives \(s^{2k-1}=1+6rC\), so \(s<7rC\). Hence
\[
 3(X+1)=C s^2+2Rs
 <49r^2 C^3+14rCR.
\]
Dividing by \(rR^2\), the right side is less than
\[
 49r/R^{4/5}+14/R^{3/5}\le 49/r+14/r=63/11<6
\]
using \(R\ge r^3\). But \(3(X+1)>6rR^2\). Contradiction.

It remains \(j=2\). Then \(s t^2=2rR^2+1\) and \(t>2R/3\), giving
\[
 s<9r/2+9/(4R^2)<5r,\qquad s\le(9r-1)/2.
\]
The second inequality holds because \(r\) and \(s\) are integers, \(r\) odd, and \(9/(4R^2)<1/2\).

Set \(E=Cs\), so \(3t=2R+E\) and
\[
 s=\frac{18rR^2+9}{(2R+E)^2}.
\]
In particular, using \((4RE+E^2)/(2R+E)^2 < E/R\),
\[
 \frac12\le 9r/2-s < (9r/2) E/R
 < \frac{45r^2}{2R^{3/5}}.
\]
If \(n\ge7\) then \(R^{3/5}\ge r^4\), so the last bound is at most \(45/(2r^2)<1/2\) for \(r=11\), contradiction.

As \(n\equiv3\bmod4\), the only remaining possibility is \(n=3,\ell=7,r=11\). Since \(C\equiv1\bmod14\) and \(C\equiv3\bmod8\), \(C\ge43\). But then \(C^d\ge43^5>11^6>Q\), impossible.

This eliminates the other mixed partition, throughout its full parameter range.

## 4. Remaining singleton t: strict restrictions

Only the singleton-\(t\) row and the same-position row from PR 198 are now still open. In the singleton-\(t\) row, \(r\equiv7\bmod8,\ \ell\equiv3\bmod8,\ n\ge5,\ r\ge23\), and \(L=t,\ H=3Cs\).

If \(d=1\), \(C=Q>R^2/2\) and \(t=3Cs-2R>C\). Then \(t^2>2rR^2+1\), so \(j=1\), and
\[
 C(3s^2-2(r+1))=2Rs-1.
\]
Since \(s=(2rR^2+1)/t<2(r+1)\), the positive right side is \(<4(r+1)R<C\). Contradiction. Consequently \(d\ge5\), \(3\nmid d\), and \(C<R^{2/5}\).

We also have \(k=1\). Indeed \(s=(t+2R)/(3C)>(2/3)R^{3/5}\), and \(t\ge17\) because it is prime and \(1\bmod8\). If \(k\ge2\) and \(t\le R\), then
\[
 s^{2k}t\ge s^4t>\frac{272}{81}R^{12/5}
 \ge \frac{272}{81}r^2 R^2>8rR^2+1\ge 2r(R+t)^2+1,
\]
contradiction. If \(t>R\), then \(s^{2k}t<8rt^2+1\), so \(s^3<24rC+1\) by \(t<3Cs\); yet \(s^3/C>(8/27)R^{7/5}\ge(8/27)r^7>25r\). Contradiction.

Finally \(j\ne1\): with \(k=1=j\), the crossed-center identity gives \(s=1+6rC<7rC\), so \(t<3Cs<21rC^2\) and
\[
 2rR^2<st<147r^2 C^3<147r^2R^{6/5}.
\]
This implies \(r^4\le R^{4/5}<(147/2)r\), impossible for \(r\ge23\). Thus \(j\ge2\). The prime 3 belongs to \(H\), so \(h\) is even. This leaves an exact system with \(k=1,\ j\ge2,\ h\) even.

## 5. Remaining same-position row: a necessary common prime divisor

From PR 198 this row has \(L=3C,\ H=st,\ d\ge5\) odd, \(C<9r\), now also \(3\nmid d\). In this row \(h\) is odd. We show \(\gcd(d,r-1)>1\). If the gcd were 1, the congruence \(C^d=Q\equiv1\bmod r\) would force \(C\equiv1\bmod r\) by Fermat and Bézout. Write \(C=1+j_0 r\); the bound \(C<9r\) gives \(1\le j_0\le8\). But \(C\equiv1\bmod2\ell\) and \(\ell\equiv3\bmod8,\ell\ge11\) give \(\ell\mid r\), hence \(\ell=r\) because both are prime. This contradicts \(r\equiv7\bmod8\). Therefore \(d\) and \(r-1\) have a common prime divisor at least 5.

## 6. Eliminate the same-position row by a bounded resultant

This improves Section 5 to a complete exclusion. Retain its \(L=3C,\ H=st,\ C<9r\), and \(r=3\cdot2^v-1,\ v\ge3\), \(n\equiv1\bmod4,\ n\ge5\). Set \(M=2^v\). Since \(2^h>r^n>M^n\), we have \(h>nv\ge2v\), so
\[
 3C=2^h-(3M-1)^n\equiv1-3nM\pmod{M^2}.
\]
Here the binomial expansion uses odd \(n\), and no higher term matters modulo \(M^2\). Therefore there are positive integers \(J,K\) with
\[
 3C=1+JM,\qquad 3n+J=KM.
\]
The bound \(C<9r<27M\) gives \(1\le J\le80\); \(J\) is odd because \(J\equiv-3n\bmod M\). Also \(C\equiv1\bmod2\ell\) and \(C>1\) imply \(C\ge2\ell+1=4n+3\), so \(n<27M/4\). Consequently
\[
 K=(3n+J)/M<81/4+80/8=30.25,\quad 1\le K\le30.
\]

Now \(JM=3C-1\equiv2\bmod\ell\). Multiply by \(K\), substitute \(KM=3n+J\), and use \(2n=\ell-1\). This yields the **bounded nonzero resultant**
\[
 \ell\mid 2J^2-3J-4K.
\]
It is odd, since \(J\) is odd, hence nonzero. Its absolute value is at most \(2\cdot80^2+3\cdot80+4\cdot30=13160\). Thus
\[
 \ell\le13160,\quad n\le6579,\quad
 M\le 3n+J\le19817,\quad 3\le v\le14.
\]
These bounds are derived, not arbitrary truncations. The remaining finite certificate uses only \(12\cdot40\cdot30=14400\) triples \((v,J,K)\); no primality assumptions are needed in the check. For each triple compute \(M=2^v,\ C=(1+JM)/3,\ n=(KM-J)/3,\ \ell=2n+1\), requiring exact integer division, \(n\ge5\), \(n\equiv1\bmod4\), \(\ell\le13160\), \(C<9r\), \(C\equiv3\bmod8\), and \(C\equiv1\bmod2\ell\). Exactly one triple remains:
\[
 (v,J,K,r,C,n,\ell)=(3,25,5,23,67,5,11).
\]
But at this triple \(2^h=r^n+3C=6\,436\,544\), strictly between \(2^{22}\) and \(2^{23}\). No such integer \(h\) exists. This eliminates the entire same-position partition, irrespective of how large the original exponents were.

A standalone integer audit and the finite Lean certificate reproduce the bounded enumeration. The arithmetic bound combines elementary binomial truncation and the order condition \(C\equiv1\bmod2\ell\); no new analytic theorem is invoked.

## 7. Eliminate the last singleton-t row

Continue Section 4, with \(L=t,\ H=3Cs,\ k=1,\ j\ge2,\ d\ge5,\ 3\nmid d\), \(n\equiv1\bmod4,\ n\ge5,\ r\ge23\). We have
\[
 2R=3Cs-t,\qquad s=t^{j-1}+6rC,\qquad st^j=2rR^2+1.
\]
Substitute the first two equations into the third to obtain the exact identity
\[
 (2t-9rC^2)s^2=6rCst+rt^2+2. \tag{3}
\]
Hence \(2t>9rC^2\). If \(j\ge3\), then \(s\ge t^2\) and (3) gives
\[
 0<2t-9rC^2 \le 6rC/t+r/t^2+2/t^4<1
\]
since \(t>(9/2)rC^2,\ C\ge2\ell+1\ge23\). Each of the three upper terms is less than \(1/3\), a contradiction. Thus **\(j=2\)** and \(s=t+6rC\).

As \(t/s<1\), dividing (3) by \(s^2\) gives \(2t-9rC^2<6rC+r+1\). Together with \(s=t+6rC\) and \(C\ge23\) this yields
\[
 (9/2)rC^2<s<5rC^2 .
\]
Indeed \(s<(9/2)rC^2+9rC+(r+1)/2<5rC^2\). Using \(R=(3Cs-t)/2\) and \(t<s\) we obtain the key two-sided bound
\[
 6rC^3<R<8rC^3. \tag{4}
\]

Now \(C^d=Q>(1-1/r)R^2>C^6\), so \(d\ge7\), and \(C^7\le Q<R^2<64r^2C^6\), so \(C<64r^2\). Therefore
\[
 r^n=R<8r(64r^2)^3=2^{21}r^7 .
\]
For \(n\ge13\) this is impossible, because \(r^6\ge23^6>2^{21}\). Since \(n\equiv1\bmod4\) and \(n\ge5\), only \(n=5,9\) remain.

**Case n=5.** Equation (4) gives \(r^4/8<C^3<r^4/6\). If \(d\ge9\), then \(C^d\ge C^9>r^{12}/512>r^{10}>Q\), since \(r\ge23\). So \(d=7\). But cubing \(C^7=Q>(1-1/r)r^{10}\) yields
\[
 C^{21}>(1-1/r)^3r^{30}>r^{28},
\]
whereas \(C^3<r^4/6\) gives \(C^{21}<r^{28}/6^7<r^{28}\). Contradiction.

**Case n=9.** Now \(C^3>r^8/8\), so \(d\ge9\) would give \(C^d\ge C^9>r^{24}/512>r^{18}>Q\). Thus \(d=7\). From \(C^{21}=Q^3<r^{54}\) and \(C^{21}>r^{56}/8^7\), we get \(r^2<8^7=2^{21}\). This bounds \(r<1449\), hence \(r=3\cdot2^v-1\) requires \(3\le v\le8\). At each of these six bases, \(Q=(r^{19}+1)/(r+1)\) fails a seventh-power test:

| v | r | auxiliary modulus | Q mod modulus |
|---:|---:|---:|---:|
|3|23|29|18|
|4|47|29|13|
|5|95|29|10|
|6|191|43|39|
|7|383|29|9|
|8|767|29|15|

Each displayed residue is outside the set of seventh powers in the indicated finite field. The certificate checks the full list (including composite bases, which only strengthens the check). Thus the last singleton-\(t\) row is eliminated.

## Status

**All seven unordered partitions are now excluded** in this precisely specified branch: singleton 3, singleton C, singleton s, singleton t, both mixed pairings, and the same-position partition. Consequently the entire radical-gap branch with exactly six support primes, an even start congruent to 6 modulo 8, a single odd prime at its left endpoint, and r≠3 is excluded (using the preceding rank-six reduction and the signed Ljunggren theorems). The r=3 branch, right-single-prime orientation, larger support and nonsquarefree gaps are not settled. These reductions rely on the previous rank-six and radical-gap hypotheses and on the signed classical theorem; they do not prove the full Erdős problem.

The accompanying Lean proofs isolate the finite modulo-7 certificate, the orientation calculation, integer resultants, and selected inequalities. They do not claim formal verification of Ljunggren’s theorem or the full previous number-theoretic reduction.
