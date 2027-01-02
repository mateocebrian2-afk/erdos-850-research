# Order-nine center st: trace separation and exact prime charts

Continuation of [PR 245](../right_single_external_five_determinant/README.md) under the accumulated rank-six odd-m external-5 reduction, focusing on the entire C∤Δ, m=2 order-nine chart (including d=1,e=3). The previous determinant \(\Delta=i-j\) in the k=l=1 case satisfies \(\nu_3(\Delta)=2\), because \(m=\min(e,\nu_3(\Delta))=2\) and e≥3. Since gcd(i,j)=1, neither i nor j is divisible by3. Put \(w=\min(c,e)-2\ge1\). In \(s^\Delta=P/Q^j,\ t^\Delta=Q^i/P\) the 3-valuations are at least \(\min(c,e)\), and exactly \(\min(c,e)\) if c≠e (the unequal valuations cannot cancel and both i,j are 3-units). As s,t=1 mod3, ordinary lifting yields \(\nu_3(s-1),\nu_3(t-1)\ge w\); equality holds for both if c≠e. Since \(st-1=0\bmod3^{w+2}\), in the equality case the two leading residues are opposite, giving \(\nu_3(t-s)=w\). Put \(z=t-s>0\). Thus 24|z, \(3^w\mid z\); if c≠e then \(\nu_3(z)=w\). In particular if d=1,e=3 then c>e, w=1 and \(\nu_3(z)=1\).
Taking the difference of the cubes in (1), and using \(st=-1\bmod r\), yields
\[
 L=\frac{z^3-3z-\eta}{r}\in\mathbb Z_{>0}. \tag{2}
\]
Here positivity holds because z≥24. Write z=24n. Because \(r(L+\eta)=z^3-3z+\eta(r-1)\), we have \(3^{w+1}\mid L+\eta\) and equality of valuation when c≠e (the z³ and r−1 terms have valuation at least w+2). The possible case L=1 is **impossible**: if η=+1 then \(r-1=z^3-3z-2=(z-2)(z+1)^2\) has valuation one at 2, contradicting u≥2. If η=−1 then \(r-1=z(z^2-3)\); the gcd of these two factors divides3, and \(z^2-3\) has exact 3-valuation one, is odd, and its quotient by3 exceeds one. Thus \((z^2-3)/3=C^f\) and C does not divide z. Since z=0 mod8, this contradicts \(z^2-3=3C^f\) modulo8 (f even). Consequently \(L\ge 3^{w+1}-1\). Further, Since \(r=1\bmod27\) and r is 1 or5 modulo8, \(r=1\) or109 modulo216, both self-inverse. Modulo216 the numerator of (2) is \(-72n-\eta\). The entire table is
| r mod216 | n mod3 | η | L mod216 |
|--:|--:|--:|--:|
| 1 | 0 | −1 | 1 (L≥217) |
| 1 | 0 | +1 | 215 |
| 109 | 0 | −1 | 109 |
| 109 | 0 | +1 | 107 |
| 1 | 1 | −1 | 145 |
| 1 | 1 | +1 | 143 |
| 1 | 2 | −1 | 73 |
| 1 | 2 | +1 | 71 |
| 109 | 1 | −1 | 37 |
| 109 | 1 | +1 | 35 |
| 109 | 2 | −1 | 181 |
| 109 | 2 | +1 | 179 |

All least residues positive. Hence
\[
 \boxed{(t-s)^3>35r,\qquad (t-s)^3>71r\text{ if }r=1\bmod8.}
\]
The second condition in particular holds for r=2 mod5 (u odd≥3). These restrictions rule out a near-balanced center pair, independently of height.

## 2. Each order-nine polynomial requires a distinct primitive prime besides r

When \(\min(c,e)=3\) and c≠e (in particular d=1,e=3), for either center prime x we have x=1 mod3 and \(\nu_3(x-1)=1\). Write \(x^3=1+9w\) with \(3\nmid w\), by lifting. The two cyclotomic polynomials satisfy
\[
 \Phi_9(x)=3(1+9w+27w^2),\qquad
 \Phi_{18}(x)=1+9w+81w^2.
\]
The prime r divides the polynomial of its order, but r=1 mod27. Every prime factor other than 3 of the first polynomial has order exactly9, and every prime factor of the second other than 3 has order exactly18: this follows from multiplying the geometric sum by x^3−1 or x^3+1 and examining the common factors (3 is absent in the second polynomial for x=1 mod3). Thus these primes are 1 modulo9. The quotient \(\Phi_9(x)/3\) in the first case, or \(\Phi_{18}(x)\) in the second, is 10 or19 mod27, not1. At least one of its prime factors q is not1 modulo27 and is different from r. Such q has \(\nu_3(q-1)=2\), and q≥19. In particular
\[
 r\le\Phi_9(x)/57\quad\text{or}\quad r\le\Phi_{18}(x)/19,
\]
depending on the sign. This is a new necessary restriction on the factorization of each order-nine polynomial, not a bound on external gap primes.

## 3. A stronger prime balance condition in the r=4 mod5 case

If r=4 mod5, previous results give u even and \(r-1=3V^2\), where \(V=2^{u/2}3^{(e-1)/2}C^{f/2}\) is positive even and divisible by3. A root of −3 modulo r is \(3V\), since \(9V^2=3(r-1)\). By (1),
\[
 (2s^3+\eta)^2\equiv-3\bmod r,\qquad
 2t^3-\eta\equiv2s^3+\eta\bmod r.
\]
Hence for one common sign \(\epsilon=\pm1\) there are integers \(q_s,q_t\) such that
\[
 2s^3+\eta=q_s r+3\epsilon V,\qquad
 2t^3-\eta=q_t r+3\epsilon V. \tag{3}
\]
They are odd by parity and positive, because \(3V<r\) excludes a negative quotient. Modulo9 they are \(2+\eta,\ 2-\eta\); hence modulo18 they are 3 and1 in the appropriate order.

Reducing the first identity modulo s uses \(2r=st+1=1\bmod s\), hence \(6V^2=-1\bmod s\). This gives \(2\eta-q_s=6\epsilon V\bmod s\). Squaring and using the norm relation yields
\[
 s\mid(q_s-2\eta)^2+6,\qquad t\mid(q_t+2\eta)^2+6. \tag{4}
\]
The latter follows identically from the t-identity.

For either prime x=s or t, denote its sign by \(\sigma\) (η or −η) and its quotient by q. From q≥1 in (3),
\[
 r\le2x^3+1+3V<2x^3+1+2\sqrt r.
\]
If r≥4x³, then for r>100 the right side is strictly less than r, contradiction. Thus r<4x³, and r>10^10 makes x>100. Consequently \(3V<4x^{3/2}\) and \(qr<3x^3\). By (4), \(x\le(q+2)^2+6\); for x≥100 this gives \(q\ge\sqrt x/2\). Indeed if q<√x/2 then \((q+2)^2+6<x/4+2\sqrt x+10<x\). Therefore
\[
 \boxed{r^2<36x^5,\quad t^2<144s^3\quad(s<t,\ r=4\bmod5).}
\]
These are unbounded restrictions on the size ratio, obtained without further Matveev or external-prime hypotheses. They are not yet a contradiction.

## 4. Certifying the smaller-center-prime range

If s≤20,000, (1) means that r is among the prime factors of either of the two explicit degree-six integers \(s^6\pm s^3+1\). Exhaust all s=7 mod24 prime in this range. For each candidate r, the center partner is exactly \(t=(2r-1)/s\); require integrality, t>s, t=7 mod24, r mod27=1, r mod5=2 or4, and exact 3-valuation e odd ≥3. Finally require that \((r-1)/(2^u3^e)\) be a square of an integer >10,000 (a necessary condition from f even and C>10,000). We do not reject large t or the square root based on a probable-prime test.

The script uses SymPy to *propose* complete factorizations. Every accepted prime factor p is independently certified recursively by factoring p−1 and exhibiting for each prime q|p−1 a Lucas witness a satisfying \(a^{p-1}=1\bmod p\) and \(\gcd(a^{(p-1)/q}-1,p)=1\). Indeed for every prime divisor h of p, the order of this witness modulo h is divisible by the full q-primary part of p−1. Thus p−1 divides h−1 and h≥p; p must be prime. All products and witnesses are checked by exact integer arithmetic, and any missing factor or witness is a hard failure. A successful zero-hit CI run will certify s>20,000 in this chart. No assertion about this range is made until that run succeeds.

The analytic and arithmetic facts in this note are conditional on the earlier exact-six, odd-m, C∤Δ, m=2 reductions. The full #850 problem, including the remaining minimal chart above the bounded range, higher center orders, even multipliers and larger ranks, remains open.
