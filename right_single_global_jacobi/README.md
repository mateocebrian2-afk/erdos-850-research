# Entire external-5 chart: reciprocity across both square factors

Continuation of [PR 252](../right_single_a1_jacobi/README.md), retaining the exact-six-support, odd-m, right-singleton b=1 hypotheses, including
\[
 3^cC^d+1=2^v r^a,\quad r-1=2^u3^eC^f,\quad
 P=2^{v+1}r^a-1=s^i t^j,\quad Q=2r-1=s^k t^l.
\]
We have \(a,d,e\) odd, \(f>0\) even, \(v>120\) even, \(r=1\bmod12,\ C>10000,\ C=5,7\bmod8\), \(\gcd(a,v)=1\), and \(r=2,4\bmod5\); \(u\) is odd exactly when \(r=2\bmod5\). The parity of c is odd exactly when C=5 mod8. All primes r,C,s,t are distinct from 2,3,5. Write \(b_0=\min(c,e)\), \(G=\gcd(v,a-1)\) with the usual convention for a=1.

This note improves PR 252 by applying the character law directly to both factors of the square, **without requiring 4|G**. All new exclusions are independent of heights and of external-prime counts.

## 1. Square-factor character law

Put
\[
 T=2^{v/2}r^{(a-1)/2},\quad A=T-1,\ B=T+1,\quad L=AB.
\]
Then \(\gcd(A,B)=1,\ A=7\bmod8,\ B=1\bmod8\), and
\[
 3^c C^d-2^u3^eC^f=rL.
\]
For any positive divisor D of L coprime to 3C, PR 252 proves by multiplication of prime characters
\[
 (C/D)=(2/D)^u(3/D)^\epsilon,\qquad
 \epsilon=\begin{cases}0&C=5\bmod8,\\1&C=7\bmod8.\end{cases}
 \tag{1}
\]
Symbols with composite odd denominator are Jacobi symbols. Also \(T=2^{v/2}\bmod C\), and \(\operatorname{ord}_C(2)\mid v\).

## 2. C=7 mod8 forces r=2 mod5 and v=2 mod4, and C=1 mod3

For C=7 mod8, the order of 2 modulo C is odd, so it divides v/2 and T=1 mod C. Thus B=2 mod C, and \((B/C)=(2/C)=+1\).

If 4|v, then T=1 mod3, so B=5 mod12, and B has no factor 3 or C. Because B=1 mod8, quadratic reciprocity and (1) give
\[
 (B/C)=(C/B)=(2/B)^u(3/B)=-1,
\]
a contradiction. Hence v=2 mod4. Since r=4 mod5 would force 4|v, we must have r=2 mod5 and u odd. The exact congruence modulo 5 is \(v+a-1=0\bmod4\) because r=2 mod5. It follows that
\[
 \boxed{C=7\bmod8\implies r=2\bmod5,\quad v=2\bmod4,\quad a=3\bmod4.} \tag{2}
\]
This eliminates the C=7,r=4 chart for all a, not just for a=1. It also recovers the earlier a=1 exclusion.

Now T=-1 mod3, hence A=1 mod3 and B contains the full 3-part of L. Since c even and e odd, c≠e; write \(\beta=\nu_3(B)=b_0\) and \(B'=B/3^\beta\). From B=1 mod8, B'=3^\beta mod8 and \((2/B')=(-1)^\beta\). Because C=3 mod4 and u odd, reciprocity and (1) yield
\[
 (B'/C)=(-1/B')(2/B')(3/B')=(2/B')(B'/3).
\]
Using \((B/C)=1\) and multiplicativity, this says
\[
 (B'/3)=\bigl[-(3/C)\bigr]^\beta=(C/3)^\beta. \tag{3}
\]
If c<e, then \(\beta=c\) is even and \(L/3^\beta=C\bmod3\) (r=1 mod3, d odd). Since A=1 mod3, \(B'=C\bmod3\). Equation (3) forces C=1 mod3. If c>e, then \(\beta=e\) is odd and \(L/3^\beta=-2^u C^f=1\bmod3\), so B'=1 mod3. Equation (3) again forces C=1 mod3.

Thus
\[
 \boxed{C=7\bmod8\implies C=1\bmod3,\quad C=31\text{ or }79\bmod120.} \tag{4}
\]
The two mod120 classes use the prior PR 243 table, where C is a quadratic residue modulo 5 in this chart.

### Divisors of the odd common exponent
Write G=2h with h odd (v=2 mod4), k=v/G odd, \(Z=2^k r^{(a-1)/G}\). Then \(T=Z^h\), and \(q_0=\operatorname{ord}_C(Z)\) is odd and divides h. For any odd j|h divisible by q0, \(Z^j=1\bmod C\), \(Z^j+1=2\bmod C\) and \(Z^j=-1\bmod3\). The same calculation as (3), now using C=1 mod3, gives
\[
 \frac{Z^j+1}{3^{\nu_3(Z^j+1)}}=1\bmod3.
\]
For any prime \(\ell\ne3\) dividing \(h/q_0\), compare j=q0 and j=q0ℓ. The exact odd geometric quotient
\[
 F=\frac{Z^{q_0\ell}+1}{Z^{q_0}+1}\mid L
\]
is 1 mod8 (since kq0≥3; otherwise Z=2 times an odd power of r but C>10000 and q0 order of 2^k, so kq0 cannot be 1). F=1 modC from \(Z^{q_0}=1\bmod C\), and F=ℓ mod3. Hence F is coprime to 3C. Applying (1) and reciprocity yields \((F/C)=(2/F)(F/3)=(F/3)\); the left side equals 1. Thus
\[
 \boxed{\ell\mid h/q_0,\ \ell\ne 3 \implies \ell=1\bmod3.} \tag{5}
\]
No restriction on additional powers of 3 follows from this quotient.

## 3. C=5 mod8: the 3-character has a fixed sign even without 4|G

Here the order of 2 modulo C has 2-valuation 2, so 4|v. If 8|v then T=1 mod C and B=2 mod C. Also T=1 mod3, B=1 mod8, B=5 mod12. The factor B is coprime to 3C, and (1) with C=5 mod8 yields \((B/C)=(2/B)^u=+1\), contradicting \((2/C)=-1\).

Consequently v=4 mod8, T=-1 mod C, and A=-2 mod C. Because T=1 mod3, all of the 3-valuation of L is in A. Let \(\beta=\nu_3(A)\), \(A'=A/3^\beta\); A is coprime to C, \(A=7\bmod8\), and \((2/A')=(-1)^\beta\). Reciprocity with C=1 mod4 and (1) yield
\[
 -1=(-2/C)=(A/C)=(3/C)^\beta(2/A')^u
 =\bigl[(3/C)(-1)^u\bigr]^\beta.
\]
Thus
\[
 \boxed{C=5\bmod8\implies v=4\bmod8,\quad
 \nu_3(L)\text{ odd},\quad (3/C)=-(-1)^u.} \tag{6}
\]
In this chart \((3/C)=(C/3)\). In particular:
* r=2 mod5 implies u odd and C=1 mod3. The congruence modulo5 forces a=1 mod4, so 4|G and the stronger PR 252 condition v=4 mod16 applies. C=13 or37 mod120 (the prior table makes C a nonresidue mod5).
* r=4 mod5 implies u even and C=2 mod3, hence C=29 or101 mod120 (C a residue mod5). This applies also when a=3 mod4, which was not covered by PR 252's G-divisible-by-4 argument.

## 4. The C=5,r=4 branch has trivial common 2-order when b0≥2

Suppose C=5, r=4 modulo 8,5 respectively, and 3|G. Then \(T=Y^3\) for the integer \(Y=2^{v/6}r^{(a-1)/6}\). As v/6 is even and v>120, Y=1 mod3 and Y=0 mod8. From C=2 mod3, the cube map is injective modulo C; \(Y^3=-1\bmod C\) gives Y=-1 mod C. The factor Y−1 divides L, is coprime to C, is 7 mod8, and is divisible by 3. Apply exactly the calculation (6) to Y−1: its 3-valuation must be odd. But
\[
 T-1=(Y-1)(Y^2+Y+1),\qquad \nu_3(Y^2+Y+1)=1
\]
since Y=1+3m gives \(Y^2+Y+1=3(1+3m+3m^2)\). The valuation of T−1 must therefore be even, contradicting (6).
\[
 \boxed{C=5\bmod8,\ r=4\bmod5\implies 3\nmid G.} \tag{7}
\]
If b0≥2 then 3|v, and gcd(a,v)=1 gives 3∤a. From (7), 3∤a−1, hence a=2 mod3. In particular a>1, and \(E=|v+1-a|\) is not divisible by3. In the C∤EΔ regime, PR 250 proves \(g=\gcd(\operatorname{ord}_s(2),\operatorname{ord}_t(2))\) is a power of3 dividing E. In fact **both** orders (not merely their gcd) are prime to 3, since each divides E. Because s,t=1 mod3, this in particular makes 2 a cubic residue modulo each center prime (indeed a (3^{\nu_3(p-1)})-th power in the unit group at either p=s or p=t). It follows
\[
 \boxed{C=5,\ r=4,\ b_0\ge2,\ C\nmid E\Delta\implies g=1.} \tag{8}
\]
In the boxed shorthand C=5 and r=4 mean residues mod8 and mod5. Thus the bound of PR 249 with \(F=gN^2\) now gives \(H<10^{48}N^4(1+2\log N)^3\), independently of d/f and a, in the unbounded-height regime (C∤vEΔ); N is the exact center sign-subgroup order. The already-bounded complementary cases are not exhausted here. Bounded N now implies effective finiteness of this entire residue branch, including arbitrary d/f. The remaining possible unbounded r=4 family must have growing N, not growing g.

## 5. No cancellation at 3 even when c=e

For c≠e, \(\nu_3(L)=b_0\) was already established. When c=e=b, necessarily C=5 mod8 (since c,e odd). By (6), if r=2 then C=1 mod3 and \(2^u=2\bmod3\); if r=4 then C=2 mod3 and \(2^u=1\bmod3\). Hence C^d and \(2^u C^f\) are opposite nonzero residues mod3. Thus
\[
 \boxed{\nu_3(L)=\min(c,e)\quad\text{in every chart, even when }c=e.} \tag{9}
\]
For c=e=b, consider the original endpoint modulo \(3^{b+1}\) and write
\[
 (2^v-1)/3^b=C^d-a\,2^u C^f\bmod3.
\]
The equality uses \(2^v=1\bmod3\) and \(r^a-1=a(r-1)\bmod3^{b+1}\), valid for b≥1. By (6), its right side is \(1+a\) for r=2 and \(-1-a\) for r=4. Since \(3^b\mid2^v-1\), the ordinary LTE formula gives
\[
 \nu_3(v)\ge b\quad\Longleftrightarrow\quad a=2\bmod3.
\]
Otherwise \(\nu_3(v)=b-1\). If a=2 mod3 and b≥2, E is coprime to3, hence both center orders are prime to 3, and g=1 also for the r=2 branch under the same earlier hypotheses. This sharpens the equal-valuation branch without assuming a bound on the external-prime count.

## 6. Consequence for bounded N across all residues

Whenever \(b_0\ge2,\ a=2\bmod3,\ C\nmid vE\Delta\), irrespective of C or r residues, 3|v and 3∤E, so both center 2-orders are 3-free and g=1. The previous PR 249/250 bounds \(v<5\cdot10^{11}Rh,\ R<8\cdot10^{13}gN^2h\), with \(h=1+\log(2H)\), now imply
\[
 3^{b_0-1}\le v<4\cdot10^{25}N^2 h^2,\qquad
 N>\frac{3^{(b_0-1)/2}}{2\cdot10^{13}(120+13b_0)}.
\]
We used \(h<120+13b_0\) from PR 250. Thus in these residue branches an unbounded family requires exponentially growing N even with no bound on d/f. In the complementary bounded-N chart any unbounded family must eventually have a=1 mod3. Combining with (2) and (6)–(8), its only possible residues are r=2 mod5, and a=7 mod12 if C=7 mod8 or a=1 mod12 if C=5 mod8. This does not exclude either of those remaining regimes.

## 7. Summary and scope

The whole variable-C chart is now restricted to **six** residue classes modulo 120, with two broad orientations:
* C=31,79: r=2, a=3 mod4, v=2 mod4, C=1 mod3, with (5).
* C=13,37: r=2, a=1 mod4, v=4 mod16, C=1 mod3, with the PR 252 divisor restrictions.
* C=29,101: r=4, C=2 mod3, v=4 mod8, and a=2 mod3 and g=1 when b0≥2 in the unbounded regime.

These restrictions hold at arbitrary height. In particular the r=4,C=7 branch is eliminated entirely, and the r=4,C=5 branch with fixed N is effectively finite without assuming d/f bounded. The previous PR 252 complete finite a=1,b0≥3 range C≤10^9 is unchanged (CI 53296674027; all 11 arithmetic transfers also passed Lean CI 53297321354). The six classes are **necessary**, not sufficient. No claim is made that the remaining residue classes, enormous finite bounds, odd rank six as a whole, even-m cases, higher ranks, or Erdős #850 have been solved. The written quadratic reciprocity proof uses classical reciprocity and the earlier chart reductions; the separate Lean file checks the sign transfers, cubic lifting identity, residue classes and common-order arithmetic, not the entire chain from the original conjecture.
