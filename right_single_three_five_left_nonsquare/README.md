# Both 3 and 5 left: nonsquare center and two residual gap patterns

Continue [PR 229](../right_single_five_left_three_center_closure/README.md) under the exact-six support, odd-m, b=1 right-singleton pattern with a unique external prime \(p\ne5\). Both 3 and 5 now belong to the same position; treat the left position. By PR 225/227,
\[
 X/2=3^c5^d,\quad r-1=2^u3^e5^f,\quad X+1=s^i t^j,\quad
 Y+1=2r-1=s^k t^h,\quad
 Z=2^w r^\eta,\ v=2w,\ a=2\eta+1.
\]
Here w even, η odd, \(\gcd(w,\eta)=1\), c,d,e odd, \(r=1\bmod3,5,\ r\ge61\), \(E=2|w-\eta|>0\) not a power of two, and \((Z-1)(Z+1)=m\,3\cdot5st\) has exactly the five distinct primes \(3,5,s,t,p\). The left odd part for X is 7 modulo8, the left odd part for Y is 3 modulo4, so the stated parity conditions follow also directly. The shared Pell squareclass obstruction of PR 220 excludes u even and f odd.

## 1. The Y center is never a square (even without restricting m's external primes)

Suppose \(2r-1=W^2\). The three allowed parities of u and f give three Pell equations, using e odd.

### u even, f even

Write \(r-1=3V^2\). Then \(W^2-6V^2=1\), with \(V\) supported on 2,3,5. The positive Pell solutions are
\[
 T_n+U_n\sqrt6=(5+2\sqrt6)^n,\quad W=T_n,\ V=U_n.
\]
Since \(W^2=2r-1=1\bmod5\), 5 does not divide W. The trace recurrence \(T_{n+2}=10T_{n+1}-T_n\), \(T_0=1,T_1=5\), forces n even (odd traces divisible by 5). Put n=2m. Then \(U_n=2T_mU_m\), so \(T_m\) is supported on 2,3,5. The trace is odd and coprime to 3 (from the norm equation or recurrence); hence \(T_m\) is a positive power of 5 (it exceeds one). This requires m odd, and \(T_m\equiv5\bmod8\) for odd m by the trace recurrence. Hence this power of 5 has odd exponent, \(T_m=5A^2\). Then \(25 A^4-6U_m^2=1\). The proven [Bennett–Walsh uniqueness theorem, Theorem 1.2, *Proc. AMS* 127 (1999), 3481–3491](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf#page=2) applies with squarefree 5 and 6; the solution (A,U_m)=(1,2) is unique. Thus m=1, n=2, W=49 and \(Y+1=7^4\), contradicting exactly two distinct center primes.

### u odd, f even

Write \(r-1=6V^2\), so \(W^2-3(2V)^2=1\). Use \(T_n+U_n\sqrt3=(2+\sqrt3)^n\), \(W=T_n,\ 2V=U_n\). Since W odd, n even, say n=2m. Again \(T_m\mid U_n\) is supported on 2,3,5. The norm forces 3 not to divide \(T_m\); 5 cannot divide \(T_m\) either, because \(T_m^2-3U_m^2=1\) would give \(U_m^2=3\bmod5\). Thus \(T_m\) is a power of 2. The trace recurrence \(T_{n+2}=4T_{n+1}-T_n\) gives odd-index traces 2 modulo4 and even-index traces odd. As \(T_m>1\), this forces \(T_m=2,\ m=1\). Hence W=7, r=25, not prime.

### u odd, f odd

Now \(r-1=30V^2\), \(W^2-15(2V)^2=1\). Use \(T_n+U_n\sqrt{15}=(4+\sqrt{15})^n\). Again n even because W odd and the trace recurrence \(T_{n+2}=8T_{n+1}-T_n\) alternates odd/even from \(T_0=1,T_1=4\). Thus \(T_{n/2}\mid U_n\) is supported on 2,3,5; 3 and 5 cannot divide it by the norm equation. It is a power of 2, and the same recurrence shows odd-index traces 4 modulo8 and even-index traces odd. This forces \(T_{n/2}=4,\ n=2\), whence W=31, r=481=13·37, impossible.

In each case the indicated fundamental Pell solution is minimal by checking smaller values of U (for D=6, U=1 gives T²=7; for D=3 and 15, U=1 works). The excluded fourth parity case, u even and f odd, has both left squareclasses 15 and is impossible by PR 220.

Thus **Y+1 is nonsquare** for this entire 3,5-left branch with b=1 and odd multiplier. This conclusion did not use the single-external-prime restriction.

## 2. Every center prime is 1 modulo3 and a quadratic residue modulo5

Since the two center residues generate 7 modulo8 at X+1 and 1 at Y+1, and Y+1 is nonsquare, they must be \(\{1,7\}\) or \(\{7,7\}\) modulo8 (two independent nonidentity residues would force both Y exponents even). Name s=7 modulo8.

If t=1 modulo8, s has odd X exponent i and even Y exponent k; nonsquareness forces the Y exponent h at t odd. If both are 7, the Y exponents have the same parity and hence are both odd, and exactly one of the X exponents is odd.

Both \(X+1,Y+1\equiv1\bmod3,5\), since r=1 modulo3,5 and \(Z^2=1\bmod3,5\). When t=1 modulo8, the Y identity implies \(t=1\bmod3,\ (t/5)=1\); the X identity then implies the same for s. When t=7, the Y identity implies the two center primes have equal characters modulo3 and modulo5, and the X identity with precisely one odd exponent forces them both to be positive. Consequently
\[
 \boxed{s,t\equiv1\bmod3,\qquad (s/5)=(t/5)=1.}
\]

We now use the single-external-prime assumption again. Prime 3 lies in minus since w even and r=1 modulo3. Prime 5 is in plus for \(w=2\bmod4\), minus for \(w=0\bmod4\). Every residue-7 center prime is in minus since its 2-order is odd; a residue-1 center may lie in either.

## 3. If 5 is in plus, necessarily w=2

Suppose \(w=2\bmod4\), so \(Z=-1\bmod5\). If the external prime p were not in minus, minus would be a product of 3 and one or both center primes. Because those primes have residues 1 or 7 modulo8, the 3-exponent would have parity even when \(Z-1=7\bmod8\) (for w≥4). Then Section 2 gives quadratic residue character at 5, contradicting \(Z-1=-2\bmod5\), a nonresidue. Thus for w≥6 we must have p in minus.

For w=2, if p is in plus, minus has 3 and the center primes only and \(Z-1=3\bmod8\) implies its 3-exponent odd. This is not a contradiction. The w=2 branch is now split according to the locations of the centers.

Suppose w=2, 5 plus, p plus. The center s=7 is in minus; t either minus or plus.
* If t is in plus, minus is \(3^\alpha s^\beta\). Residue 3 modulo8 forces \(\alpha\) odd and \(\beta\) even. The Y exponent at s is even and X odd; hence s grows and \(\beta=k\). The p-free factor size lemma of PR 227 forces \(\alpha>e\), so c=e=1 (the common exponent divides \(2^4-1=15\)). Then 5 grows, f=1 by PR 215's exact valuation at 5. This gives r=15·2^u+1 with c=e=f=1. The left squareclass obstruction forces u odd. As \(X/2=3\cdot5^d\), d odd, reducing modulo9 yields \(3\mid a\), hence \(\eta=1\bmod3\). But \(9\mid Z-1=4r^\eta-1\) (since \(\alpha>1\)) gives \(\eta 2^u=1\bmod3\), forcing u even. Contradiction.
* If t is in minus, both center primes are in minus and plus contains 5 and p. If t residue1, only s X parity differs; t Y exponent odd. If t7, both Y exponents odd and X exponents of different parity. The 3 gap exponent must be odd from the minus residue 3. If it strictly exceeded its Y exponent e then exactly the same common-exponent argument as in the split case gives c=e=f=1, u odd and the modulo9 contradiction. Thus it does not exceed e, and the p-free factor lemma forces a center surplus prime. The other center grows; the unchanged center prime is t if t=1 modulo8, or may be renamed t if both are 7. If the 3 endpoint exponents differ, its gap exponent is 1 by PR 215's exact valuation (v=4). If they agree, their common exponent divides 15, and the absence of surplus gives the same value 1. Hence \(Z-1=3s^k t^\delta=3(2r-1)t^{\delta-h}\) with \(\delta>h\). This grouped case is not yet excluded.

Accordingly the rigorous conclusion for this branch is the following. For w≥6, p in minus forces plus to contain 5 and the other center t=1 modulo8 (a pure supporting factor is impossible). Since t=1 modulo3, \(Z+1=5^\gamma t^\delta\equiv2\bmod3\) forces \(\gamma\) odd; yet plus=1 modulo8 forces \(\gamma\) even. Contradiction. Thus **w=2 is necessary**. In the p-in-minus subcase its exact factors are
\[
 Z-1=3^\alpha s^\beta p^\ell,\quad Z+1=5^\gamma t^\delta,\quad
 t\equiv1\bmod8,\ \gamma\text{ odd}.
\]
In the p-in-plus subcase the preceding split contradiction leaves the grouped centers in minus (and 5,p in plus). No assertion that w=2 itself is impossible is made.

## 4. If 5 is in minus, the external prime is the entire plus factor

Suppose \(w=0\bmod4\), so both 3 and 5 are in minus. Since all center primes are 1 modulo3, plus (=2 modulo3) must contain p. Hence minus has only supporting primes, and Section 2 together with \(Z+1\equiv2\bmod3,5,\ Z+1\equiv1\bmod8\) gives
\[
 p\equiv2\bmod3,\quad(p/5)=-1,\quad \ell \text{ odd},\quad p\equiv1\bmod8 .
\]
Indeed any center factor in plus has residue 1 modulo8 (a residue-7 prime must be in minus), character +1 modulo5 and residue 1 modulo3. Write \(\alpha=\nu_3(Z-1),\gamma=\nu_5(Z-1)\) and let S denote the product of both center gap powers (whether in plus or minus), so \(Z^2-1=3^\alpha5^\gamma S p^\ell\). By Section 2, \(S=1\bmod3,\ (S/5)=1\). Minus residue 7 modulo8 implies \(\alpha\equiv\gamma\bmod2\), because the center factors are all residue 1 or7.

The p-free factor size lemma of PR 227 forces an unchanged prime in minus whose gap valuation exceeds its Y valuation. We eliminate both left primes as candidates.

### 3 cannot have surplus gap valuation

If \(\alpha>e\), then c=e odd, and since X left part exceeds the Y odd part, d>f so \(\gamma=f\). Dividing the exact difference gives
\[
 5^{d-f}-2^u=r3^{\alpha-c} S p^\ell.
\]
Taking quadratic characters modulo5, the LHS has character \((-1)^u\) and the RHS \((-1)^{\alpha-c+1}=(-1)^f\), because c odd, \(\alpha\equiv\gamma=f\bmod2\), and p's character negative with odd exponent. Thus u and f have the same parity.
But reduction modulo3, since \(\alpha>c\), gives \(5^{d-f}=2^u\bmod3\), so \(u\equiv d-f=1-f\bmod2\) (d odd). Contradiction.

### 5 cannot have surplus gap valuation

If \(\gamma>f\), then d=f odd, and c>e, hence \(\alpha=e\) odd. Thus \(\gamma\) odd and \(\gamma-f\) even. Dividing the exact difference gives
\[
 3^{c-e}-2^u=r5^{\gamma-f} S p^\ell .
\]
Modulo3, the RHS is 2 since r,S=1, \(\gamma-f\) even, and \(p^\ell=2\); hence \(-2^u=2\bmod3\), so u even. But with d=f odd, c,e odd, and u even, the two left halves have shared squareclass 15, forbidden by the PR 220 Pell descent. Contradiction.

The surplus prime in minus must therefore be center. If the center residues are 7 and 1, the 7-prime exponents differ (odd in X, even in Y), so the residue-1 prime is the unchanged surplus prime in minus. If both center residues are 7 they already lie in minus. Thus in either case both center primes are in minus and all four supporting primes are in minus. Plus consists of the external prime power alone; PR 225 forces this power to be the external prime itself.

Summarizing, for 5 minus we have
\[
 \boxed{w\equiv0\bmod4,\quad Z+1=p\text{ prime},\quad Z-1=3^\alpha5^\gamma s^\beta t^\delta}
\]
and precisely one center prime is unchanged with excess gap valuation while the other grows (the latter because X+1>Y+1). The unchanged prime is t in the residue pair \(\{7,1\}\); in the pair \(\{7,7\}\) rename it t.
Furthermore \(\alpha,\gamma\) are odd: if even, the 3 exponent c=e (both odd) would have a gap valuation \(\alpha\ge e\) of opposite parity, hence \(\alpha>e\), which was excluded. So both are odd. No left exponent has excess gap valuation in this branch.

## Scope

Unrestricted (within the prior b=1 rank-six odd-m pattern) 3,5-left matches have nonsquare \(Y+1\), a new obstruction obtained by the Pell trace and quartic uniqueness. For exactly one external prime, the only surviving g=2 patterns have \(w=2\) when 5 is in plus, or a pure external prime plus with both centers in minus and one unchanged center exponent when 5 is in minus. The w=2 grouped centers and split-center possibilities are not settled, nor is the pure external case. Primary classical inputs and inherited structure are written proofs; trace recurrence, finite residues and conditional quartic transfer have isolated Lean checks.
