# Both-left rank-six branch: double Matveev and exact lattice reduction

This is a finite reduction and exhaustive certificate for the **right-singleton, b=1, both 3 and 5 left** case left by [PR 240](../right_single_mixed_global_closure/README.md). It is independent of the number or multiplicities of external primes. We use only the endpoint equations and the earlier congruence conclusions:
\[
 3^c5^d+1=2^v r^a,\qquad r-1=2^u3^e5^f,
 \tag{1}
\]
where r is prime, c,d,e,a positive odd, f positive, \(u\ge2,\ v\ge4,\ 4\mid v\).
In particular no assumption on equality of center exponents is made. The input e odd follows from the odd part of \(r-1\) being 3 modulo4; we do **not** use any additional parity restriction on u or f.

## 1. Two real logarithmic linear forms

Let \(H=\log(2^v r^a)>1,\ B=2H,\ h=1+\log B\). The coefficients of both forms below have absolute value at most B: for example c log3 and ae log3 are each less than H, and \((v+au)\log2<H\), by (1). We use \(\log2>1/2\), \(\log3,\log5>1/2\). The elementary numerical bounds \(\log2<0.7,\log3<1.1,\log5<1.61,\log10<2.4\) can be checked by the series in §3.

We use Theorem 9.4 (real case) in [Bugeaud–Mignotte–Siksek, Annals of Mathematics 163 (2006), p. 985, full primary article](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf), the explicit multiplicative form of Matveev's theorem (see also [Matveev 2000](https://www.mathnet.ru/eng/im314)). For rational positive integer bases the height is their logarithm. Substituting \(D=1\), the theorem with coefficient bound B gives the following deliberately rounded constants:
* bases 2,3,5: every nonzero multiplicative form has \(\log|\Lambda|>-3\cdot10^{11}h\);
* bases 2,3,5,r: \(\log|\Lambda|>-3\cdot10^{13}(\log r)h\).

Indeed the theorem's coefficient is \(1.4\cdot30^{t+3}t^{4.5}\), times the product of the heights. The displayed constants exceed those obtained with the above rational upper bounds on \(\log2,\log3,\log5\); zero exponents, if any, can simply be omitted (smaller t and product, or the one-base bound directly).

First take
\[
 \Gamma_2=(c-ae)\log3+(d-af)\log5-(v+au)\log2.
\]
By (1),
\[
 0<\Gamma_2=\log\frac{2^vr^a-1}{2^v(r-1)^a}
 <a\log(1+1/(r-1))\le a/(r-1).
 \tag{2}
\]
Positivity follows from \(r^a-(r-1)^a\ge1\). If \(r-1\ge a\), then \(0<\Gamma_2<1\) and its multiplicative form satisfies \(e^{\Gamma_2}-1<2a/(r-1)\) (convexity of exp on [0,1] and \(e<3\)). Matveev gives \(\log(r-1)<\log(2a)+3\cdot10^{11}h\). As \(r<2(r-1)\), \(a<H\), and \(\log(4H)<2h\), we have
\[
 \log r<4\cdot10^{11}h.
 \tag{3}
\]
If \(r-1<a\), (3) follows even more directly from \(r\le2a\).

The second multiplicative form is exactly
\[
 \Lambda_1=3^c5^d/(2^vr^a)-1=-e^{-H}.
\]
It is nonzero. Its four-logarithm Matveev bound gives
\[
 H<3\cdot10^{13}(\log r)h<1.2\cdot10^{25}h^2. \tag{4}
\]
Consequently \(H<10^{33}\). Indeed if \(H\ge10^{33}\), set \(y=\sqrt{H/10^{33}}\ge1\). Then \(h=1+\log(2\cdot10^{33})+2\log y<81+2(y-1)\le81y\). Substituting in (4) gives \(H<1.2\cdot10^{25}\cdot81^2H/10^{33}<H\).

## 2. Integer lattice certificates for ordinary linear forms

For n=3 or4 and positive integer B,C, take integer approximations \(L_i\) to \(C\log p_i\) with \(0\le C\log p_i-L_i<2\), for the bases \(p_i=2,3,5\) (and r if n=4). The rank-n integer lattice has basis rows
\[
 (e_i,L_i)\quad(1\le i<n),\qquad (0,\ldots,0,L_n).
\]
Here \(e_i\) denotes the standard coordinate vector in dimension n-1. If every nonzero vector in the lattice has norm greater than \(10 B\), then every nonzero coefficient vector of integers \(|b_i|\le B\) has
\[
 |\Gamma|=\left|\sum_i b_i\log p_i\right|>B/C. \tag{5}
\]
Otherwise its associated lattice vector would have first n-1 coordinates bounded by B and last coordinate bounded by \(B+2nB\le9B\), giving squared norm at most \(84B^2<100B^2\).

The verifier uses fpylll to **find**, not to certify, a basis R. It checks every row belongs to the original lattice using the last-coordinate congruence, and that \(|\det R|=L_n\); hence it is exactly a basis of the original lattice. Write \(G_i\) for the Gram matrix of the initial i rows, \(D_i=\det G_i\), \(D_0=1\). The squared length of the i-th Gram–Schmidt vector equals \(D_i/D_{i-1}\). If for every i the exact integer inequality \(D_i>100B^2D_{i-1}\) holds, every nonzero lattice vector has norm \(>10B\): project orthogonally to the span preceding its last nonzero basis coefficient. This is the certificate checked by the script using integer Bareiss determinants. There is no dependence on the floating-point LLL decision.

For the three-log form (2), a certificate with coefficient bound B and \(H\le B/2\) gives \(r-1<a C/B\le C/2\), thus \(r<C\). Using (4)'s first inequality to update H, the following certificates suffice:
| B | C | Consequence |
|--:|--:|:--|
| \(2\cdot10^{33}\) | \(10^{107}\) | H < 10^18 |
| \(2\cdot10^{18}\) | \(10^{62}\) | H < 3*10^17 |
| \(6\cdot10^{17}\) | \(10^{60}\) | H < 2*10^17 |
| \(4\cdot10^{17}\) | \(10^{58}\) | r < 10^58 |

The first update uses \(3\cdot10^{13}\cdot257\cdot81<10^{18}\), the second \(3\cdot10^{13}\cdot149\cdot45<3\cdot10^{17}\), and the third \(3\cdot10^{13}\cdot144\cdot44<2\cdot10^{17}\), using natural logarithm bounds from §1 and \(\log6<2\).

## 3. Rigorous logarithm approximations

The Python function atanh_floor uses a fixed integer scale \(S=10^9 C\). For \(z=p/q\in[0,1/3]\),
\[
 \log((1+z)/(1-z))=2\sum_{j=0}^\infty z^{2j+1}/(2j+1).
\]
It starts at \(t_0=\lfloor Sz\rfloor\) and recursively sets \(t_{j+1}=\lfloor t_jz^2\rfloor\). Induction gives \(0\le Sz^{2j+1}-t_j<2\), since \(z^2\le1/9\). Therefore each integer term \(\lfloor2t_j/(2j+1)\rfloor\) is a lower approximation with error less than 5. The omitted tail after N terms is bounded by \(3S/3^{2N+1}<1\), checked by integer comparison. For integer n write \(n=2^k m\), \(1\le m<2\), and use the series for log2 (z=1/3) and log m (z=(n−2^k)/(n+2^k)). Dividing the sum by the padding scale and flooring yields \(0\le C\log n-L<2\), because the pre-division error is less than \((k+1)(5N+1)<10^9\). The script uses N=180 throughout.

## 4. Exhaustive second reduction

In (1), \(r<10^{58}\) means there are only 155,325 triples \((u,e,f)\) with \(u\ge2,e\ge1\) odd, f≥1 and \(r-1=2^u3^e5^f<10^{58}\). Every prime r survives division by primes 7 through 500 (with equality permitted). The resulting **superset** has 47,841 elements. It contains composite numbers; that cannot remove a valid case.

For each r in that superset the verifier seeks and checks (5) for the four-log ordinary form
\[
 \Gamma_1=c\log3+d\log5-v\log2-a\log r
 =\log(1-e^{-H})
\]
with \(B=4\cdot10^{17}\), trying \(C=10^{94},10^{97},10^{100}\) in order. Any missing certificate is a hard failure, not an exclusion. Once all are verified, we obtain
\[
 B/C<|\Gamma_1|<2e^{-H}\quad\Longrightarrow\quad
 H<\log(2C/B)<\log C<240.
\]
Here \(H>1\) and the elementary bound \(-\log(1-x)<2x\) for \(0<x<1/2\) were used.

As every exponent c,d is less than \(2H<480\), only 57,600 positive odd pairs remain. Also \(r^a<\exp(H)<2^{480}\), because e (Euler's number) <4. The verifier collects the odd powers a of all surviving r below this conservative cap (85,044 distinct powers). For each pair it computes \(3^c5^d+1\), removes its exact power of 2, and checks whether the remaining part lies in this set when v is a positive multiple of4. Zero hits is the required final certificate.

**Verified result:** [GitHub Actions run 53287185063](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53287185063) succeeded. All four 3-log certificates and all 47,841 4-log certificates passed the exact integer tests (every 4-log test passed at C=10^94). The audit digest was `cd257d362c764555824841a89eaff3adc168680adab4c1405ef4cf257be9eb3d`. The final scan tested 57,600 odd exponent pairs against 85,044 candidate powers with **zero hits**. This excludes the both-left pattern under the preceding structural reduction, with arbitrary external primes. The analytic input is the published Matveev estimate, not a theorem proved in Lean. No claim is made about even m, higher support rank, or the remaining right-singleton pattern with 5 external. 
