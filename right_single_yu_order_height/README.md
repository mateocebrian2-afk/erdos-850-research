# External 5: finite height for each fixed 3-exponent, via real and 2-adic logarithms

Continuation of [PR 248](../right_single_order_nine_trace/README.md) and [PR 245](../right_single_external_five_determinant/README.md), for the **entire remaining exact-six-support odd-m, right-singleton b=1, external-5 chart**, not only order nine. This is a new effective finiteness reduction, not a proof of absence of solutions. We retain
\[
 3^c C^d+1=2^v r^a,\quad
 r-1=2^u3^e C^f,\quad
 P=2^{v+1}r^a-1=s^i t^j,\quad
 Q=2r-1=s^k t^l.
 \tag{1}
\]
The exponents a,e,d are odd positive, f even positive, v≥4 even, u≥2; r,C,s,t are distinct primes >5, \(C>10000\), r=1 mod12. The two center primes are 1 mod3 and are 7 mod8 or 1 mod8, with at least one 7 mod8. Their exponent pairs are primitive, \(\Delta=il-jk\) is odd/nonzero (PR 245). The earlier center resultant ([PR 214](../right_single_b1_even_a_closure/README.md)) is
\[
 E=|v+1-a|>0,\quad st\mid 2^E-1.
 \tag{2}
\]
For completeness, \(E=0\) gives \(P=(Q+1)^a-1=Q F\). The odd geometric sum F has all primes dividing Q, since P and Q have identical support. For each such odd prime p, LTE gives \(\nu_p(F)=\nu_p(a)\); hence F divides a, contrary to F>a since a=v+1>1. For E≠0, reduce \(2r=1,\ 2^{v+1} r^a=1\) modulo each center prime, invert units and obtain (2).

## 1. Two explicit logarithmic estimates

Set \(H=\log(2^v r^a)>1,\ R=\log r,\ h=1+\log(2H)\). Since \(f\ge2,\ \log C<R/2\). The real logarithmic estimate proved in [PR 243](../right_single_external_five_variable/README.md), using the explicit theorem of Matveev as stated in [Bugeaud–Mignotte–Siksek, Theorem 9.4, printed p.989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21), gives
\[
 H<3\cdot10^{13}(\log C)Rh<1.5\cdot10^{13}R^2h.
 \tag{3}
\]
It also gives \(H<1.2\cdot10^{25}(\log C)^2h^2\) by the double real logarithm argument in PR 243.

The additional input in this note is a **2-adic** estimate for v. Use Yu's 2007 theorem, in the explicit form of [Gherga–Siksek, *Efficient resolution of Thue–Mahler equations*, Theorem 5.4 and (24), Algebra & Number Theory 19 (2025), p.683](https://msp.org/ant/2025/19-4/ant-v19-n4-p02-p.pdf#page=19). That theorem explicitly derives the bound from [Yu 2007, p.190](https://doi.org/10.1515/FORUM.2007.009). In its notation, for n=2, number field \(\mathbb Q\) (degree D=1), and prime 2 (residue degree and ramification index both 1), with bases 3,C and exponents 2c,2d, the nonzero multiplicative form is
\[
 \Lambda=3^{2c}C^{2d}-1.
\]
Both bases are odd units at 2; their natural logarithmic heights exceed the theorem's minimum \(1/(16\exp(2)D^2)\). The coefficient bound \(B=\max(2c,2d)\) is ≥3 if either exponent ≥2; the exceptional B=2 could only give c=d=1 and can be treated by \(3C+1<4C\) directly. Here B<4H since log3 and log C exceed 1/2. For the normalized rational 2-adic absolute value, \(\log\|\Lambda^{-1}\|_2=(\log2)\nu_2(\Lambda)\).

Explicitly, the coefficient in the valuation bound, after dividing the theorem by log2, is
\[
 \frac{(16\exp(1))^6 2^{5/2}\log4\log2}{\log2}
     \frac{2}{\log2}
 =4(16\exp(1))^6 2^{5/2},
\]
times \((\log3)(\log C)\log B\). With \(\exp(1)<3,\ 2^{5/2}<6,\ \log3<2\), the numerical multiplier including log3 is strictly below \(4\cdot48^6\cdot6\cdot2<10^{12}\). No dependence on C beyond log C is hidden in this constant.

From (1), \(3^c C^d\equiv3\bmod4\) and its sum with 1 has exact 2-valuation v. Thus \(\nu_2(\Lambda)=v+1\). Since \(\log(4H)<h\), we obtain
\[
 \boxed{v<10^{12}(\log C)h<5\cdot10^{11}Rh.} \tag{4}
\]
If c=d=1, \(v\log2\le\log(3C+1)<\log(4C)\), which satisfies the same deliberately generous bound. The exponents in (1) also give \(aR<H\). Therefore (3) and (4) yield the **linear-in-log-r upper bound for the center resultant**
\[
 E<2\cdot10^{13}Rh. \tag{5}
\]
For example, \(E\le\max(v+1,a)\), and \(Rh>1\), so the small +1 is absorbed. This upper bound applies regardless of the sign of \(v+1-a\).

## 2. Compare the upper bound with a product of two orders

The already bounded cases are set aside first:
* If \(C\mid\Delta\), PR 245 gives \(H<10^{34}\).
* If \(C\mid E\), then \(C\le E\le\max(v+1,a)<3H\), so \(\log C<h\); the double real estimate \(H<1.2\cdot10^{25}(\log C)^2 h^2\) gives \(H<10^{33}\) exactly as in PR 243.

Consider now \(C\nmid\Delta E\). Let \(o_s,o_t\) denote the multiplicative orders of 2 modulo s,t, and \(g=\gcd(o_s,o_t)\). From (2), \(o_s,o_t\mid E\). Regardless of whether a center prime is 1 or7 mod8, Euler's supplementary law implies 2 is a quadratic residue. For a prime 7 mod8, its order is odd (because s−1 has 2-valuation one). For the possible 1 mod8 center prime, its order may be even, but **at least one of s,t has odd order**, so g is odd. Also g divides \(\gcd(s-1,t-1)\) which divides \(st-1\). We must be careful when Q has nonunit exponents: although \(st-1\) is not Q−1 in general, any divisor of s−1 and t−1 divides
\(Q-1=s^k t^l-1=2(r-1)\).
Therefore the odd common order g is supported on \(\{3,C\}\), and since C∤E we have
\[
 g=3^j,\quad g\le3^e. \tag{6}
\]

In the group of nonzero residues mod r modulo sign, let \(N\) be the exact order of the subgroup generated by s,t. By PR 245, \(N=3^b,\ 2\le b\le e\), because \(C\nmid\Delta\). Both center primes have nontrivial order modulo sign (they are between 2 and r/2); for either x=s or t of exact sign-order \(3^w\), \(1\le w\le b\), its actual order is \(3^w\) or \(2\cdot3^w\). Hence r divides the cyclotomic polynomial
\[
 x^{2\cdot3^{w-1}}\pm x^{3^{w-1}}+1<3x^{2N/3}.
\]
It is positive and nonzero. Since \(R>2\log3\), we obtain the deliberately weakened \(\log x>R/(2N)\). By the definition of the order of 2, \(x\le2^{o_x}-1\), so \(o_x>\log x/\log2>\log x\). Therefore
\[
 E\ge \operatorname{lcm}(o_s,o_t)=o_so_t/g>R^2/(4N^2g). \tag{7}
\]
This is the key comparison: two separate center orders give a product lower bound quadratic in R, whereas the Yu/Matveev estimate is linear in R times h. It requires no assumption that the orders are statistically independent.

## 3. Effective uniform bound for each fixed e

Write \(F=gN^2\ge1\). Combining (5) with (7),
\[
 R<8\cdot10^{13}Fh,\qquad
 H<10^{41}F^2h^3.
 \tag{8}
\]
The second inequality follows by substituting the first in (3): \(1.5\cdot10^{13}(8\cdot10^{13})^2=9.6\cdot10^{40}\).

We now bound H **without assuming a height cutoff**:
\[
 \boxed{H<10^{48} F^2(1+\log F)^3.} \tag{9}
\]
Otherwise write \(H=10^{48} F^2(1+\log F)^3y^3\), y≥1. Using \(\log 10<2.4,\log2<1,\log(1+\log F)\le\log F\),
\[
 h<118+5\log F+3\log y\le118(1+\log F)y.
\]
Here \(\log y\le y-1\). Substituting in (8) contradicts the assumed H because \(10^{41}\cdot118^3<10^{48}\).

By (6) and \(N\le3^e\), \(F\le3^{3e}\). Thus the entire remaining odd-m rank-six external-5 chart, **for every fixed e**, satisfies the conservative explicit bound
\[
 \boxed{H<10^{48}\,3^{6e}(1+4e)^3.} \tag{10}
\]
The two earlier bounded cases C|Δ or C|E satisfy this as well. In particular for each fixed valuation \(e=\nu_3(r-1)\), all endpoints, centers and exponents lie in an explicitly finite set, irrespective of how many external gap primes occur.

This does **not** solve the full chart: e is not known to be bounded, and the bound in (10) is huge. The next refinement shows that keeping either 3-exponent bounded is already sufficient.


## 3.1. In fact fixing the smaller of the two 3-exponents suffices

Write \(b_0=\min(c,e)\). If c≠e, the unequal-valuation argument of PR 245 gives a selected center prime x (s or t) with \(\nu_3(x^\Delta-1)=b_0\). Since x=1 mod3, lifting gives the **exact tradeoff**
\[
 \nu_3(x-1)+\nu_3(\Delta)=b_0.
\]
We have \(g\mid x-1\) and \(N\mid|\Delta|\) in the C∤EΔ case, and g,N are 3-powers. Therefore
\[
 gN\le3^{b_0},\quad N\le3^{b_0-1},\quad F=gN^2\le3^{2b_0-1}. \tag{11}
\]
If c=e, simply use \(F\le3^{3e}=3^{3b_0}\). This yields a uniform effective bound \(H<10^{48}3^{6b_0}(1+4b_0)^3\), valid without deciding the relative sizes of c,e; for unequal c,e one can replace the power \(3^{6b_0}\) by \(3^{4b_0-2}\) (and the factor \(1+4b_0\) is still more than enough). The earlier finite cases C|Δ or C|E are covered as well.

Consequently any unbounded family in this chart has **both c,e unbounded**, not just e. In the C∤EΔ case a lower bound complements (11). The left equations give \(3^{b_0}\mid2^v-1\), hence \(3^{b_0-1}\mid v\) by LTE. Combining \(v<5\cdot10^{11}Rh\) and \(R<8\cdot10^{13}Fh\) gives
\[
 F>\frac{3^{b_0-1}}{4\cdot10^{25}h^2}.
\]
Thus an unbounded family must drive the order parameter F at least exponentially in the smaller 3-exponent, up to the explicitly bounded logarithmic factor; this is a quantitative obstruction, not merely a restriction on the number of cases. If d<f, the earlier identity \(e=1+\nu_3(v)\) applies because c>e, so the 3-primary depth of v must grow in any such unbounded family.

## 4. Sharper bound for the minimum order-nine case

When \(N=9\), each center prime satisfies \(r\le x^6+x^3+1<3x^6\), so \(\log x>R/12\) (since R>2 log3). Thus \(E>R^2/(144g)\). If \(e=3,d=1\), then \(C\nmid\Delta,\ \nu_3(\Delta)=2,\ k=l=1,\ c>e\) from PR 245. PR 248 gives \(\nu_3(s-1)=\nu_3(t-1)=1\). Hence when \(C\nmid E\), \(g\le3\). The same is true whenever \(N=9,c\ne e,\min(c,e)=3\) and C∤ΔE, by the valuation transfer in PR 248. Combining with (5) and (3):
\[
 R<9\cdot10^{15}h,\qquad H<2\cdot10^{45}h^3.
\]
If \(H\ge10^{52}\), write \(H=10^{52}y^3\), \(y\ge1\). Then \(h<127+3(y-1)\le127y\), whereas \(2\cdot10^{45}\cdot127^3<10^{52}\), contradiction. Thus **the entire d=1,e=3 minimal chart is now effectively finite** with
\[
 H<10^{52},\qquad R<1.2\cdot10^{18}.
\]
The C|E or C|Δ cases have smaller H bounds already; when applying the R estimate to those cases, one may instead use the elementary \(R\le H\), or the direct double-real estimate as appropriate. For d=1,e=3 specifically C∤Δ; in C|E we have H<10^33 but a direct bound on R follows \(\log r<4\cdot10^{11}(\log C)h<4\cdot10^{11}h^2\) (since C∣E gives log C<h), which is much smaller than the displayed R bound. There is no claim of computational exhaustion up to these huge limits.

## 5. What can and cannot remain unbounded

Combining all previous results and (10), an unbounded family in the right-singleton external-5 odd-m chart would require all of:
* C∤v (PR 243), C∤Δ (PR 245), C∤E (here);
* both c,e→∞; at least one of the common order g and sign-subgroup order N must go to infinity along any sequence with H unbounded (otherwise (9) is uniform); the product parameter F satisfies the quantitative restriction in §3.1;
* when d=1, C non-Wieferich and \(e=1+\nu_3(v)\); when d≥3, C Wieferich, with higher odd valuation if d<f.

The effective bound combines a real logarithm estimate, a genuinely 2-adic estimate, exact center resultant and multiplicative orders. It is not a finite modular test extrapolated to arbitrary height. Both analytic estimates are explicit published inputs, not proved in Lean. The next structural objective is the unbounded 3-primary order / common-order regime. The broader even-m case, larger support ranks and #850 itself remain open.

## Verification record

[Lean run 53293777714](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53293777714) passed all 13 named arithmetic lemmas (exact common-divisor transfer, explicit Yu-constant arithmetic, resultant comparison and height-cutoff lemmas). No sorryAx or trustCompiler; standard axioms only. The analytic Matveev/Yu estimates remain external published inputs; the full order argument is a written proof. Bounds (9)–(11) have not been exhausted computationally and have not received human peer review.
