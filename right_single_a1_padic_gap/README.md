# The a=1 chart: cyclotomic sector and a 3-adic inhomogeneous gap bound

Continuation of [PR 259](../right_single_three_generator_packing/README.md). Work in the surviving exact-six-support odd-m right-singleton external-5 chart with a=1:
\[
 3^c C^d+1=2^v r,\qquad r-1=2^u3^eC^f,\qquad
 P=2^{v+1}r-1=s^i t^j,\quad Q=2r-1=s^k t^l.
\]
We retain all standing hypotheses. In particular b0=min(c,e), m=min(d,f), \(g=\gcd(\operatorname{ord}_s(2),\operatorname{ord}_t(2))=3^\gamma\) if C∤vEΔ. By PR 252, C=5 mod8, v=4 mod16, and for b0≥2, r=2 mod5 and u odd. Let
\[
 v=4w,\quad \operatorname{ord}_C(2)=4q,\quad q\mid w,\quad
 \nu_3(q)=\nu_3(w).
\]
Also c,d,e odd and f even, and PR 256 gives \(\nu_3(2^v-1)=b_0\) even when c=e. By PR 259, \(m^3v/g<1.3\cdot10^{64}h^5\), and \(h<120+13b_0\) where \(h=1+\log(2H)\). Complementary C-divisibility cases were already effectively finite; the 3-adic growth assertions here concern the potentially unbounded case. All residue statements below use b0≥3 unless noted.

## 1. Locate the exact C-power in one cyclotomic sector

Let \(L_0=2^v-1\) (the original gap factor). From
\[
 r L_0=3^c C^d-2^u3^e C^f
\]
and d≠f, its exact C-valuation is m. For b0≥3, 3 divides w, q is divisible by 3, and w/q is coprime to 6 (it is odd and has no factor of 3). Set \(X=2^{v/6}=2^{2w/3}\). Its order modulo C is exactly 6, since
\[
 \gcd(4q,2w/3)=(2q/3)\gcd(6,w/q)=2q/3.
\]
Thus C divides \(X^2-X+1\), and none of \(X-1, X+1, X^2+X+1\) (the possible common primes 2,3 are absent). In the factorization
\[
 L_0=X^6-1=(X-1)(X+1)(X^2+X+1)(X^2-X+1)
\]
the full exact C-power is in the last factor. Hence
\[
 \boxed{C^m\mid X^2-X+1<X^2=2^{v/3},\quad m\log C < (v/3)\log2.} \tag{1}
\]
This is an exact sector bound requiring neither an upper estimate for the Euler totient nor an asymptotic approximation.

If c≤e, then d>f (otherwise \(3^cC^d\le3^eC^f<r-1\)). Here m=f. The endpoint equations give
\[
 (d-f)\log C+(c-e)\log3>(u+v)\log2.
\]
Equation (1) yields **\(d>4f\)**, in particular \(d\ge4f+1\). This excludes the entire ratio d/f≤4 in c≤e at arbitrary b0≥3.

If d<f, c>e and m=d, the same sector bound yields
\[
 c\log3 > (2v/3)\log2+R-\log2
\]
because \(H=c\log3+d\log C+\log(1+(3^c C^d)^{-1})=v\log2+R\). Thus c grows at least exponentially in e in this subchart, as \(v\ge3^{e-1}\), and c-e eventually exceeds any \(\gamma\le e-1\).

One more elementary consequence in a=1: \(\gcd(c,d)=1\). Otherwise for an odd common prime j, put \(W=3^{c/j}C^{d/j}\). The factorization \(W^j+1=(W+1)(W^{j-1}-W^{j-2}+\cdots-W+1)=2^v r\) has an even first factor and odd second factor >1. Primality of r forces \(W+1=2^v\). But 4|v gives \(W=2^v-1=0\bmod5\), incompatible with W supported only on 3 and C>10000.

## 2. Normalize the small cofactor modulo 3^γ

Write \(b=b_0\) and
\[
 v=2\cdot3^{b-1}k,\qquad 3\nmid k.
\]
The case c=e has \(\nu_3(v)=b-1\) by PR 256 with a=1; the unequal case has the same equality from PR 243. Thus k is a positive integer. Since b is odd and v=4 mod16, \(k=2\bmod8\). Since \(g\mid v\) and \(\gamma\le b-1\), PR 259 yields
\[
 \boxed{k\le v/(2g)<6.5\cdot10^{63}(120+13b)^5.} \tag{2}
\]
For \(W_b=(4^{3^{b-1}}-1)/3^b\), the exact normalized binomial lift gives
\[
 W_{b+1}=W_b+3^b W_b^2+3^{2b-1}W_b^3,\quad W_b=1\bmod3.
\]
Hence \(W_{b+1}\equiv W_b\bmod3^b\), and for any t≤b,
\[
 (2^v-1)/3^b=(4^{3^{b-1}k}-1)/3^b\equiv kW_t\bmod3^t. \tag{3}
\]
The limiting unit is \(W_\infty=\log_3(4)/3\) (here log_3 denotes the 3-adic logarithm, not a real base-3 logarithm). Indeed if \(Y=2^v-1\) has 3-valuation b, then \(\log_3(1+Y)\equiv Y\bmod3^{2b}\); dividing gives \(L_0/3^b\equiv k\log_3(4)/3\bmod3^b\). The estimate follows termwise since for degree j≥2, \(jb-\nu_3(j)\ge2b\). These identities can also be used purely via integer modular powers and (3), without evaluating a transcendental logarithm.

All of C,s,t are 1 modulo g, because g divides their orders of 2. Also r=1 mod \(3^e\). Dividing the exact gap by \(3^b\), reduction modulo \(g=3^\gamma\) yields:
\[
 \begin{array}{ll}
 c<e:& kW_\infty\equiv 1-2^u3^{e-c}\pmod{3^\gamma},\\
 c=e:& kW_\infty\equiv 1-2^u\pmod{3^\gamma},\\
 c>e:& kW_\infty\equiv 3^{c-e}-2^u\pmod{3^\gamma}.
 \end{array} \tag{4}
\]
In the first row put \(t=\min(\gamma,e-c)\); then \(kW_\infty=1\bmod3^t\). In the other rows, u odd gives \(-2^u=(-2)^u=1\bmod3^{1+\nu_3(u)}\). Thus if c=e, \(kW_\infty=2\bmod3^{\min(\gamma,1+\nu_3(u))}\); if c>e, \(kW_\infty=1\bmod3^{\min(\gamma,c-e,1+\nu_3(u))}\).

## 3. Apply an inhomogeneous 3-adic logarithm theorem

The additive constant in (4) matters; a homogeneous p-adic logarithm theorem by Yu would not directly justify the next step. Use instead Éric Gaudron, [*Minorations simultanées de formes linéaires de logarithmes de nombres algébriques*, Bull. SMF 142 (2014), Theorem 2.1, printed p.5 (PDF p.7)](https://numdam.org/item/10.24033/bsmf.2658.pdf#page=7). We checked the theorem in the primary source. Specialize its parameters to k(number field)=Q, \(p_0=3,\ n=t=s=D=1,\ \alpha_1=64,\ u_1=\log_3(64)\), \(\beta_{1,1}=k\) (the positive integer above), \(\beta_{1,0}=-A\) where A=9 or 18. The theorem explicitly includes this nonzero constant coefficient.

Here \(v_3(u_1)=2\), so \(|u_1|_3=1/9\); the radius parameter squared is \(1/3\), and the theorem's real parameter \(\mathfrak e=3\) satisfies \(e\le\mathfrak e\le(1/3)/(1/9)\) and its small-log hypothesis. The one-element logarithm family is independent since \(u_1\ne0\); the form's linear coefficient k is nonzero so s=1. Take \(a_1=64\), \(\log B=\max(1,\log k,\log A)\); the theorem's integer \(\mathfrak a\) is at most 2 because the argument of its inner logarithm is \(<3+1+4.2<9\), and \(\log3>1\). Also \(1+\log64/\log3<6\), \(\log B<3+\log k\), \(2\log3<2.4\).

The theorem, with these deliberately enlarged numerical factors and conversion to valuation via \(\log3>1\), gives
\[
 \boxed{\nu_3(k\log_3(64)-A)<10^{61}(1+\log k)\quad(A=9,18).} \tag{5}
\]
Indeed \(12\cdot10^{59}(5.4+\log k)<10^{61}(1+\log k)\) for k≥1. Nonvanishing is included in the theorem since its linear rank is 1. Thus (5) is a proved explicit inhomogeneous bound, not an assumption that the digits of a 3-adic logarithm are random. Classical arithmetic of the 3-adic logarithm and Gaudron's theorem are external mathematical inputs, not kernel-formalized in Lean here.

As \(\log_3(64)=3\log_3(4)=9W_\infty\), (4) and (5) yield
\[
 \boxed{
 \begin{array}{ll}
 c<e:&\min(\gamma,e-c)<10^{61}(1+\log k),\\
 c=e:&\min(\gamma,1+\nu_3(u))<10^{61}(1+\log k),\\
 c>e:&\min(\gamma,c-e,1+\nu_3(u))<10^{61}(1+\log k).
 \end{array}}\tag{6}
\]
By (2), \(1+\log k<180+5\log b\). Also \(3^{b-1}\le v<1.3\cdot10^{64}g(120+13b)^5\) gives \(b-\gamma<181+5\log b\). Consequently in the c<e chart, a hypothetical unbounded family must have
\[
 e-c=O(\log c),
\]
with explicit constant above. If c<e and e-c≥γ, the two inequalities imply \(b<10^{65}\): otherwise write \(b=10^{65}y,\ y\ge1\), bound \(\log b<156+(y-1)\) and obtain \(b< (10^{61}+1)961 y<10^{65}y\). Likewise c=e eventually requires \(\nu_3(u)=O(\log b)\); when d<f, (1) shows c-e eventually exceeds γ, so the same restriction on the valuation of u holds there. For c>e in general, (6) only controls the **minimum**, not the individual quantities.

## 4. Two exact CRT exclusion certificates for large gaps

The numerical constant in (5) is huge. The modular identity (3) allows much sharper rigorous exclusions in a vast finite range, without searching values of k, c, e or the primes. For a requested t≤b, let
\[
 M_t=3^t,\quad I_t=W_t^{-1}\bmod M_t,\quad K_t=\text{least positive }k=I_t\bmod M_t,\ k=2\bmod8.
\]
For c<e, if \(\gamma\ge t\) and \(e-c\ge t\), (3)–(4) force \(k\ge K_t\). The accompanying Python verifier computes these residues exactly by modular exponentiation of 4 at exponent \(3^{t-1}\) modulo \(3^{2t}\), division by \(3^t\), modular inversion and CRT.

To verify γ≥t throughout b≥B0, it suffices to check
\[
 3^{B_0-1}>1.3\cdot10^{64}\,3^{t-1}(120+13B_0)^5.
\]
This inequality persists for all larger b: the left grows by 3 each increment, and the polynomial on the right grows by at most \((6/5)^5<3\) since \(120+13B_0\ge65\).

Two exact certificates are supplied:
* t=208, B0=400, B1=10^6: \(K_{208}>6.5\cdot10^{63}(120+13B_1)^5\). No solution in \(400\le c\le10^6\) can have e−c≥208.
* t=900, B0=1100, B1=10^65: \(K_{900}>6.5\cdot10^{63}(120+13B_1)^5\). No solution in \(1100\le c\le10^{65}\) can have e−c≥900.

The second upper endpoint encompasses the entire previously possible large-gap region left by the Gaudron bound. Hence in the unbounded chart with a=1,c<e, c≥1100, we obtain the unrestricted conclusion \(e-c<\gamma\): the exact certificates cover c up to 10^65 and (6) excludes the contrary condition beyond that height. We have **not** checked an astronomical number of cases individually: two exact CRT lower bounds exclude the entire stated intervals. Nor do these certificates exclude small gaps; for an unbounded family the still-allowed difference e−c is now logarithmic in c rather than arbitrary.

## Scope

This continues the large common 3-order strategy on a=1. It gives the exact C-sector bound, new d/f and coprimality restrictions, explicit inhomogeneous 3-adic inequalities, and two reproducible finite exclusions of large gaps. The remaining small-gap c<e situation and the c>e/equal cases with low 3-valuation of u remain open. No full proof of Erdős #850 or of the odd rank-six case is claimed. Lean checks the exact sector and lift identities, arithmetic of the numerical transfer and integer cutoff constants; Gaudron's theorem and the analytic specialization are written external inputs.

### Reproducible verification

- [Lean CI 53311322032](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53311322032): all 14 named theorems passed with standard axioms only, no `sorryAx` or `trustCompiler`.
- [Exact audit CI 53311153871](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53311153871): all 300 normalized lifts and both CRT certificates passed. At t=208 the 100-digit least residue exceeds the 100-digit bound; at t=900 the 430-digit residue exceeds the 395-digit bound. Full residues are printed by the verifier.
