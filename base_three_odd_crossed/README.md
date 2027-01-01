# Base three, odd-u: eliminate simultaneous odd right exponents

Follow-up to [PR 200](../base_three_radical_gap/README.md). Work in its remaining branch: even starts, exactly six primes of support, squarefree radical gap, one odd left prime 3, \(u\) odd, and \(X>Y\). The prior reductions give \(a=\ell\) or \(\ell^2\) for an odd prime \(\ell\), \(a\equiv1\bmod8\), \(u\ge3\), and
\[
 R^2=3^{a-1},\quad U=2^u<R^2,\quad
 B,C\equiv1\bmod24,\quad s,t\equiv7\bmod24.
\]
Write
\[
 3R^2+1=4BC^d,\qquad 3U+1=B^e C,
\quad s^{2k}t=6R^2+1,\quad st^j=6U+1,
\]
with \(d\ge2,\ e\ge1,\ k\ge1,\ j\) odd, and \(R^2-U=BCst\). The two crossed identities of PR 200 are
\[
 3st=4C^{d-1}-B^{e-1},\qquad s^{2k-1}-t^{j-1}=6BC. \tag{1}
\]

## 1. An exact common identity

Put \(A=C^{d-1}, F=B^{e-1}, S=s^{2k-1}, T=t^{j-1}\).
We have
\[
 3st=4A-F,\quad S-T=6BC,\quad stT=2BCF-1.
\]
Eliminating \(BC\) and \(st\) yields the exact identity
\[
 \boxed{SF-4AT=3.}
\]
This holds regardless of the parity of \(d,e\), and supplies a second small constant equation coupled with (1).

## 2. Simultaneous odd d,e force an equation with difference one

Suppose \(d,e\) are both odd. Set \(z=C^{(d-1)/2}>1\), \(w=B^{(e-1)/2}\ge1\). Both are \(1\bmod24\). The first equation in (1) factors as
\[
 (2z-w)(2z+w)=3st .
\]
Both factors are positive odd integers, and \(2z-w\equiv1\bmod24\), \(2z+w\equiv3\bmod24\). The three distinct prime factors on the right are \(3,s,t\), with \(s,t\equiv7\bmod24\). The smaller factor cannot contain 3 (it is \(1\bmod24\)). Its only possible values with that residue are 1 and \(st\). If it were \(st\), the larger factor would be 3, impossible. Therefore
\[
 \boxed{2z-w=1},\qquad w=2z-1,\qquad 3st=4z-1.
\]
In particular \(e>1\) and \(B\le w<2z,\ C\le z\).

Put \(q=BC\), \(N=a-1\). The right equations now have the special form
\[
 3\cdot3^N+1=4q z^2,\qquad 3\cdot2^u+1=q(2z-1)^2.
\]
Since \(q<2 z^2\), the first equality gives
\[
 3^N<16z^4,\qquad z>3^{N/4}/2.
\]
Subtract the two equalities; after multiplying by \(z-1\), an exact calculation gives
\[
 3\cdot 2^u-3(3^N-2^u)(z-1)=qz-1>0 .
\]
Consequently
\[
 0<\frac{3^N-2^u}{2^u}<\frac1{z-1},
\quad
 \boxed{(3^N-2^u)(3^{N/4}-2)<2\cdot2^u.} \tag{2}
\]
All exponents in (2) are integers because \(8\mid N\). This is an exponential proximity result, not a heuristic about distribution of prime factors.

## 3. Bound the exponents and exhaust them

We use the explicit two-logarithm bound in J. C. Lagarias, [*Ternary expansions of powers of 2*, J. London Math. Soc. 79 (2009), 562–588](https://arxiv.org/pdf/math/0512006#page=10), Lemma 2.2(1), equation (2.4), proved using Rhin's estimate as applied by Simons and de Weger. In its notation for all positive integers \(q\) and all integers \(p\),
\[
 \left|\log_3 2-p/q\right|\ge \frac1{1200q^{14.3}}.
\]
This is a cited external analytic input with precisely the needed absolute-value domain. For \(p=N,q=u\), it gives the deliberately weaker bound
\[
 \Lambda=N\log 3-u\log 2\ \ge\frac{\log3}{1200u^{13.3}}
 >\frac1{1200(2N)^{14}},
\]
since \(2^u<3^N<2^{2N}\), so \(u<2N\). On the other hand, by Section 2,
\[
 0<\Lambda=\log(1+(3^N-2^u)/2^u)
 <1/(z-1)\le2/z<4\cdot3^{-N/4}.
\]
It follows that
\[
 3^{N/4}<4800(2N)^{14}. \tag{3}
\]
For \(N=400\) the opposite strict inequality holds (integer certificate \(3^{100}>4800\cdot800^{14}\)). For \(N\ge400\) increasing by eight, the ratio of the two sides increases by
\[
 9\left(\frac{N}{N+8}\right)^{14}\ge9(50/51)^{14}>1
\]
(the last inequality is the exact integer check \(51^{14}<9\cdot50^{14}\)). Therefore (3) implies \(N\le392\).

This leaves only the 49 positive multiples \(N=8,16,\dots,392\). For each, let \(u_0\) be the largest odd exponent with \(2^{u_0}<3^N\), obtained from the binary length of \(3^N\). The left side of (2) decreases as \(2^u\) increases, while its right side increases. Thus it is enough to check \(u=u_0\). The standalone Python audit and Lean's finite certificate show that **every one** of the 49 pairs has
\[
 (3^N-2^{u_0})(3^{N/4}-2)\ge2\cdot2^{u_0}.
\]
No pair passes (2). Thus simultaneous odd \(d,e\) are impossible throughout the entire remaining odd-u base-three pattern; we did not assume a bound on the candidate Wieferich prime or rely on its numerical search coverage.

## 4. Consequences for the unresolved parity cases

At least one of \(d,e\) is even. If \(a=\ell^2\), then the two coprime odd cyclotomic factors
\[
 (3^\ell+1)/4,\qquad (3^{\ell^2}+1)/(3^\ell+1)
\]
each exceed one and their product is \(B C^d\), so each is the power of precisely one of \(B,C\). They are coprime: their gcd can only divide \(\ell\) by lifting, but \(\ell\nmid (3^\ell+1)/4\) for odd prime \(\ell\) (Fermat gives \(3^\ell+1\equiv4\bmod\ell\)). If \(d\) were even, one factor would be a square, contradicting the signed Ljunggren theorem for the odd exponent \(\ell\), with negative base either \(-3\) or \(-3^\ell\). Hence \(d\) is odd when \(a=\ell^2\), and the previous exclusion forces **\(e\) even** in that subcase.

If \(e\ge2\), \(B\) has valuation one in \(3^a+1\) and valuation at least two in \(3\cdot2^u+1\). Its order of 3 modulo \(B\) is \(2\ell\) or \(2\ell^2\), so \(B\nmid a\). Odd-prime lifting applied to
\[
 (3\cdot2^u)^a+1=3^a(2^{ua}-1)+(3^a+1)
\]
gives \(v_B(2^{ua}-1)=1\), so \(B\nmid u\) and \(B\) is not Wieferich to either base 2 or base 3. This complements the high-\(C\) constraint from PR 200. It is not a nonexistence proof for the other parity cases.

If \(d\) is odd in any surviving case, \(d\ge3\), \(e\) is even, and the same lifting argument used in PR 200 gives the stronger condition \(C^3\mid3^{C-1}-1\): a base-3 super-Wieferich prime is required. More precisely \(v_C(3^{C-1}-1)=d\), because the order of 3 modulo \(C\) divides \(2a\) and \(C\nmid a(C-1)\); valuation is unchanged along the corresponding multiples of that order. In particular any prime-square \(a\) case needs such a prime. We do not assume there are no super-Wieferich primes.

## Status

The \(r=3,\ u\) odd branch remains open if at least one of \(d,e\) is even. All cases with both odd have been excluded, with a cited analytic bound and an exact finite verification. The square-exponent subcase \(a=\ell^2\) now forces \(e\) even. The analytic input is not kernel-formalized; the integer identities, numerical comparisons and finite grid are checked separately in Lean and Python. No general resolution of rank six or Erdős #850 is claimed.
