# Entire left-single pattern with odd multiplier and no external primes excluded

Continuation of [PR 206](../odd_multiplier_left_single/README.md). Let \(D=|Y-X|=mR_0\) where \(R_0\) is the common radical of the two consecutive triples, and suppose m is odd. In the exact six-prime support pattern with the single odd supporting prime r at the left endpoint, the crossed reciprocity reduction gives
\[
 X=2r^a,\quad Y=2^{u+1}r^b,\quad
 X+2=2^{v+1}P^cQ^d,\quad Y+2=2P^eQ^f
\]
with odd \(a,b\), \(u,v\ge2\), \(r\equiv3\bmod4\). The two centers have exactly the primes s,t. All five primes \(r,P,Q,s,t\) are distinct and odd. The result of PR 206 shows that the center residues are 1 and 7 or both 7 modulo 8, so 3 cannot be in the center.

**Theorem.** In this entire support pattern, for every odd m, a matching pair must have \(r\ne3\) and a prime divisor of \(D\) outside \(R_0\). Moreover, **5 is always such an external prime**, including when \(a=1\). Thus arbitrary odd m supported only on \(R_0\) are completely excluded for the left-single branch. There is no height restriction on starts, exponents, m, or support primes.

## 1. Completely eliminate r=3, without any restriction on the odd multiplier

Use the classical primitive-divisor theorem of Bang–Zsigmondy (Zsigmondy, [*Zur Theorie der Potenzreste*, 1892, pp. 265–284](https://zenodo.org/records/2131326); modern precise statement [Lemma 1.2](https://www.sciencedirect.com/science/article/pii/S0021869319303886)). It says that for each integer \(n>2\), \(z^n-1\) for integral \(z>1\) has a prime of exact multiplicative order n, except \(z=2,n=6\). We also use the n=2 case for z=2 (prime 3). We use only this proven classical theorem as an external input, not a prime-distribution conjecture.

For odd a, \(3^a+1\) has exactly the two odd primes P,Q. For every divisor \(d>1\) of a, a primitive prime of \(3^{2d}-1\) has order \(2d\), hence divides \(3^d+1\) and therefore \(3^a+1\). These primes are distinct for distinct d. Consequently \(\tau(a)-1\le2\). Since \(a=1\) gives \(X+2=8\) with no odd primes, a must be an odd prime \(\ell\) or its square.

For either power \(a=\ell^j,\ j\in\{1,2\}\), every odd prime p of \(3^a+1\) has order dividing \(2\ell^j\) but not dividing \(\ell^j\). It cannot have order two, because then it divides \(3+1=4\). Hence its order is \(2\ell\) or \(2\ell^2\), giving
\[
 P\equiv Q\equiv1\pmod\ell .
\]
But the odd right part at Y satisfies \(2^u3^b+1=P^eQ^f\). Reduction modulo \(\ell\) gives \(\ell\mid 2^u3^b\), i.e. \(\ell=3\). Then \(a=3\) or 9. The odd part at X is respectively
\[
 (3^3+1)/4=7,\qquad (3^9+1)/4=7\cdot19\cdot37.
\]
Neither has exactly two odd supporting primes. This eliminates r=3 for **every** odd multiplier, even if m contains external primes. It also simplifies the much longer squarefree-gap base-three treatment.

## 2. Modulo 5 forces a specific external prime whenever a>1

Now \(r\ne3\), so 3 belongs to the right endpoint, say \(P=3\), \(Q=C\). The congruence \(X\equiv Y\bmod3\) and odd a,b imply that u is even. By the same primitive-divisor argument for \(r^{2d}-1\), every divisor \(d>1\) of a introduces a distinct odd right prime of order \(2d\) not dividing \(r+1\). Since 3 already divides \(r+1\), \(\tau(a)-1\le1\). Thus a is one or an odd prime; in the latter case the only new prime is C and \(\operatorname{ord}_C(r)=2a\).

Suppose 5 is not a supporting prime. Then neither triple has an entry congruent to zero modulo 5. The only possible starts avoiding zero in three consecutive residues are 1 or 2 modulo 5. Write \(a=2k+1,\ b=2h+1,\ u=2j\). Both
\[
 X=(2r)(r^k)^2,\qquad Y=(2r)(2^j r^h)^2
\]
have the same nonzero quadratic character modulo 5, whereas 1 and 2 have opposite characters. Hence \(X\equiv Y\bmod5\), and **5 divides D and is external**. This argument uses neither the size orientation nor the exponent ordering.

If \(a>1\), C cannot equal 5, since \(2a=\operatorname{ord}_C(r)\mid C-1\) and \(a\ge3\). None of the other support primes can be 5 either: r is 3 modulo 4, P is 3, and the center residues are 1 or 7 modulo 8. Therefore 5 necessarily divides m and lies outside \(R_0\), on the whole a>1 branch, without any assumption about other factors of m.

## 3. Stronger obstruction: the odd right part at Y cannot be square

This eliminates the need for the no-external-prime assumption in the conclusion of Section 2.

Suppose \(2^u r^b+1=z^2\). The odd integer z is greater than one, and
\[
 (z-1)(z+1)=2^u r^b.
\]
As in the square-center theorem of PR 206, the two factors have gcd 2, one has 2-adic valuation one, the other \(u-1\); in particular \(u\ge3\). If r occurred in the higher-valuation factor, the other factor would equal 2, forcing z=3 and the higher factor equal to 4, contradiction. Consequently the factors are \(2r^b,2^{u-1}\), giving
\[
 r^b=2^{u-2}\pm1.
\]
For b odd and greater than one, neither \(r^b-1\) nor \(r^b+1\) is a power of two, because the corresponding odd geometric or alternating geometric sum is greater than one. Therefore \(b=1\). In the surviving \(r\ne3\) branch, u is even, so \(u\ge4\). Because \(r\equiv3\bmod4\), the minus sign is mandatory:
\[
 r=2^{u-2}-1.
\]
But \(u-2\) is even, so 3 divides r. This contradicts \(r\ne3\).

Thus the odd right part of Y is **not a square**. As \(u\ge3\), it is 1 modulo 8. The support at this endpoint is \(\{3,C\}\). If \(C\equiv5\) or \(7\bmod8\), then the two independent nonidentity residues 3 and C in the order-two group of units modulo 8 could produce 1 only with both exponents even. This would give a square, contradiction. Hence **\(C\equiv1\) or \(3\bmod8\)**, in particular \(C\ne5\). Together with Section 2 and PR 206, this proves that 5 cannot be a support prime anywhere but must divide D. Equivalently:
\[
 \boxed{5\mid m,\qquad 5\nmid R_0.}
\]
This holds for every odd m, every left-single six-prime match, and all positive exponents, with no bound or assumption on the other prime factors of m. The entire no-external-prime branch is immediately impossible. Even any multiplier coprime to 5 is impossible.

## 4. Independent structural cross-check of the no-external-prime branch

For comparison, here is the original primitive-factor count argument, which independently rules out the no-external-prime branch from Sections 1–2 and PR 206 without using Section 3. Assume every prime of m belongs to \(R_0\), equivalently \(\operatorname{rad}(D)=R_0\). Section 1 excludes r=3. Section 2 then forces \(C=5\) and \(a=1\). By PR 206, absence of an external prime for \(r\ne3\) forces \(X<Y\) and \(a\ge b\). Since b is positive we have \(b=1\). Thus
\[
 D=2r(2^u-1),\qquad \operatorname{rad}(2^u-1)\in
 \{3\cdot5st,\ 3\cdot5str\}.
\]
It is important that r **may** divide \(2^u-1\) when the endpoint exponents are equal; we do not discard this case. Since 5 divides the Mersenne factor, \(4\mid u\). It has at most five distinct prime factors.

For every divisor \(d>1\) of u, except \(d=6\), Zsigmondy gives a distinct prime of order d for 2. Thus
\[
 \tau(u)-1-\mathbf1_{6\mid u}\le5.
\]
With \(4\mid u\), this allows only:
* \(u=2^h\), \(2\le h\le5\);
* \(u=12\);
* \(u=4\ell\), \(\ell\ne3\) an odd prime.

Indeed if \(3\nmid u\) the divisor count is at most 6; the exponent of 2 is at least two, so the odd part is one or a single prime (then the exponent of 2 must be two). If \(3\mid u\), the divisor count is at most seven, so only \(2^2\cdot3\) is possible.

**Power of two.** Any odd prime divisor of \(2^u-1\) has order a power of two greater than one. Order 2 gives the prime 3, order 4 gives the prime 5, every greater order implies the prime is 1 modulo 8. None has residue 7 modulo 8, yet the center of the residue-6 start must have a prime of residue 7. Contradiction.

**u=12.** \(2^{12}-1=3^2\cdot5\cdot7\cdot13\) (all indicated primes). Only 7 has a possible center residue (1 or 7 modulo 8), but two different center primes are mandatory. Contradiction.

**u=4\ell.** The divisors \(2,4,\ell,2\ell,4\ell\) supply five distinct primes of those exact orders, so these exhaust the at-most-five-prime support. Orders 2 and 4 are exactly primes 3 and 5. Consequently r must divide \(2^u-1\) (otherwise only four primes could occur), and r,s,t have orders divisible by \(\ell\). They are all 1 modulo \(\ell\). But \(X+1=2r+1=s^i t^j\equiv1\bmod\ell\) forces \(r=\ell\), incompatible with \(r\equiv1\bmod\ell\). Contradiction.

The entire stated no-external-prime pattern is therefore impossible. Equivalently, **an external prime is mandatory** for a six-prime match with odd m and one odd supporting prime at the left endpoint. This does not claim that external primes are impossible; nor does it settle the reverse single-odd-prime pattern or even m.

## Verification and dependencies

The stronger result uses the earlier rank-six support pattern and reciprocity, the non-square center theorem of PR 206, the classical primitive-divisor theorem for the base-three elimination, and the elementary factorization and residue lemmas. The orientation lemma and additional primitive-count use in Section 4 are only needed for the independent cross-check. Lean checks the exact modular obstruction, the abstract field reduction, the divisor-budget split, and final finite arithmetic. We do not present the entire theorem (especially Zsigmondy and the earlier rank-six reduction) as kernel-formalized. The independent residue audit enumerates all masks modulo 5 and the abstract divisor-budget cases. Human peer review and priority assessment remain pending.
