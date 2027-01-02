# Quadratic reciprocity on the whole gap: close the a=1, C=7 mod 8 branch

Continuation of [PR 250](../right_single_three_adic_order_split/README.md), for the remaining exact-six-support odd-m, right-singleton b=1, external-5 chart:
\[
 3^c C^d+1=2^v r^a,\quad
 r-1=2^u3^e C^f.
\]
We retain a,d,e odd, f even positive, v≥4 even, r=1 mod12, r=2 or4 mod5. C>10000, v>120, gcd(a,v)=1; the 3-exponent c is odd if C=5 mod8 and even if C=7 mod8. We call \(b_0=\min(c,e)\) (not the right exponent b=1). The gap factor is
\[
 L=2^v r^{a-1}-1,\qquad
 3^cC^d-2^u3^eC^f=rL.
 \tag{1}
\]
We prove new unrestricted exclusions and necessary congruences, then a cheap exact finite sieve based on them. We do **not** close the whole a=1 chart.

## 1. A character constraint on every prime of the gap

Let p be any odd prime of L other than 3,C. By (1), the left products coincide modulo p and all their factors are units. Taking quadratic characters (negative exponent differences are allowed in the unit group), the parity of d−f is odd, so
\[
 \left(\frac C p\right)=
 \left(\frac2p\right)^u\left(\frac3p\right)^\epsilon,
 \qquad
 \epsilon=\begin{cases}0&C=5\bmod8,\\1&C=7\bmod8.\end{cases}
 \tag{2}
\]
This holds for external primes as well as supporting primes! Consequently for any positive odd factor A of L with \(\gcd(A,3C)=1\), the same identity holds for Jacobi symbols with denominator A. The argument does not restrict the number of external primes.

Set
\[
 G=\gcd(v,a-1),\quad Z=2^{v/G}r^{(a-1)/G},
\]
with gcd(v,0)=v when a=1. Thus \(L=Z^G-1\), G is even, Z even, and \(r=1\bmod C\). Also \(C\mid2^v-1\) from the endpoints. Write \(o=\operatorname{ord}_C(2)\). By the supplementary law for 2, \(o=4q\) with q odd if C=5 mod8, and o odd if C=7 mod8.

## 2. Unbounded exclusion when 4 divides G

Suppose \(4\mid G\) and let \(A=Z^{G/2}+1\mid L\). Its prime factors are all 1 mod4 because the order of Z at any such prime has 2-adic valuation at least two. Also \(A=1\bmod8\) since \(v/2\ge3\), and \(A=5\bmod12\) since G/2 even and Z coprime to3. In particular 3 does not divide A.

If C=7 mod8, its odd order o divides v/2, hence \(A=2\bmod C\): C does not divide A. Quadratic reciprocity applied to (2) yields
\[
 (A/C)=(C/A)=(2/A)^u(3/A)=-1,
\]
because A=1 mod8 and 5 mod12. But \((A/C)=(2/C)=+1\), contradiction.

If C=5 mod8 and 8|v, similarly \(o\mid v/2\), A=2 mod C and C does not divide A. Now (2) gives \((C/A)=(2/A)^u=+1\), while reciprocity gives \((A/C)=(2/C)=-1\), contradiction.

We conclude
\[
 \boxed{4\mid G\ \Longrightarrow\ C=5\bmod8,\quad \nu_2(v)=2.} \tag{3}
\]
In particular **C=7 mod8 forces a=3 mod4**: if a=1 mod4, \(2^v r^{a-1}=1\bmod5\) forces 4|v and thus 4|G, contradiction. This completely eliminates C=7 in the a=1 branch, without any height or external-prime-count bound.

## 3. Divisor reciprocity forces an even tighter shape

Continue with 4|G and (3). Write \(v=4w,\ G=4h,\ k=w/h\), all w,h,k positive odd. Let
\[
 q_0=q/\gcd(q,k),\qquad \operatorname{ord}_C(Z)=4q_0,\qquad q_0\mid h
\]
(the order follows from Z=2^k modulo C). For any odd j|h with \(q_0\mid j\), put \(n=kj\). Then \(q\mid n\), so \(I=2^n\bmod C=Z^j\bmod C\) is a primitive fourth root of unity. Also n≥3, since otherwise q=1, which would give C=5. The factors
\[
 A_j=Z^j-1,\qquad B_j=Z^j+1
\]
divide L and are coprime to C, with A_j=7 mod8 and B_j=1 mod8. Since Z=-1 mod3 (k odd), we have \(3\nmid A_j\) and \(\nu_3(B_j)=\nu_3(Z+1)+\nu_3(j)=:\beta_j\). With C=5 mod8 so C=1 mod4 and \(\epsilon=0\), (2) gives
\[
 (I-1/C)=(A_j/C)=+1,\qquad
 (I+1/C)=(B_j/C)=\lambda^{\beta_j},
 \quad \lambda=(3/C)(-1)^u.
\]
For the latter equality, remove the exact 3-power, and use \(B_j=1\bmod8\), \((2/3)=-1\); A_j requires no removal. Since \((I-1)(I+1)=-2\bmod C\), and \((-2/C)=-1\), necessarily \((I+1/C)=-1\). Hence \(\lambda=-1\) and every \(\beta_j\) odd.

There is also a rigid exponent condition. Let \(M=(C-1)/4\), which is odd. The element \(2^M\) has order4 since 2 is a quadratic nonresidue. By Euler's criterion,
\[
 (I-1/C)=((I-1)^2)^M=(-2I)^M=-2^{(n+1)M}.
\]
The condition that this equals +1 is equivalent to \(n+1=2\bmod4\). Thus n=1 mod4 for **every** j as above. Taking j=h gives w=1 mod4, so
\[
 \boxed{4\mid G\ \Longrightarrow\ v=4\bmod16,\quad (3/C)=-(-1)^u.} \tag{4}
\]
Taking j=q0 and j=q0ℓ for any prime ℓ dividing h/q0 shows every such ℓ is 1 mod4. There is also a character restriction on these extra factors. If \(\ell\ne C\), then
\[
 F_\ell=\frac{Z^{2q_0\ell}+1}{Z^{2q_0}+1}\mid L,\quad
 F_\ell=\ell\bmod C
\]
by the alternating geometric expansion. It is coprime to 3,C and 1 mod8: Z^{2q0} is divisible by8 (as \(kq_0\ge3\)). Therefore (2) and reciprocity give
\[
 \boxed{\ell\mid h/q_0,\quad\ell\ne C
   \ \Longrightarrow\ \ell=1\bmod4,\quad(\ell/C)=1.} \tag{5}
\]
Since 3 cannot divide h/q0, if 3|h then 3|q0, hence C=1 mod3. In that case (4) makes u odd and r=2 mod5. Thus for r=4 mod5 and 4|G we must have 3∤G. In particular if \(b_0\ge2,\ a=1\bmod4,\ r=4\bmod5\), then 3|v, 3∤a by gcd(a,v)=1, and 3 cannot divide a−1 (else 3|G); hence a=5 mod12. These restrictions apply to arbitrary positive odd a, not just a=1.

## 4. Specialize a=1: the only potentially unbounded case

For a=1, G=v, Z=2, h=w, q0=q, k=1. Thus C=5 mod8, \(v=4w,\ w=1\bmod4,\ q\mid w,\ q=1\bmod4\), and all prime factors of w/q are 1 mod4 (and, except possibly C itself, residues modulo C). In addition \(\beta_j=1+\nu_3(j)\), since Z+1=3. Hence \(\nu_3(w)\) is even and equals \(\nu_3(q)\), as 3∤w/q. By \(3^{b_0-1}\mid v\):
* if \(b_0\ge2\), then 3|q and C=1 mod3; (4) gives u odd and r=2 mod5, so C is a nonresidue modulo5 by the earlier table;
* if r=4 mod5, we necessarily have \(b_0=1\), already effectively finite by the earlier determinant/height reduction;
* if \(b_0\ge3\), then 9|q and \(\nu_3(q)\) is even, C=1 mod9. With C=5 mod8 and C a nonresidue mod5, C=37 or253 mod360.

In particular, the entire previously possible a=1 C=7 family is ruled out, and any unbounded-height family with a=1 must eventually satisfy the preceding C=5,r=2 restrictions. The condition \(C\mid w\) is already an effectively bounded case (C|v); hence in an unbounded regime every additional prime of w/q is a quadratic residue modulo C.

For any odd n≥3 dividing q (therefore also w), the factors \(2^n\pm1\) divide L but are coprime to C because order(C)=4q. Using (2) as above gives the necessary identities
\[
 \left(\frac{2^n-1}{C}\right)=1,\qquad
 \left(\frac{2^n+1}{C}\right)=(-1)^{1+\nu_3(n)}.
\]
If q∤n, then \(2^{2n}+1\) is coprime to C and3 and is 1 mod8, hence
\[
 \left(\frac{2^{2n}+1}{C}\right)=1.
\]
There are further individual-prime constraints: every p≥5 other than C whose exact 2-order divides 4q is a divisor of L and satisfies \((p/C)=(2/p)\), because C=1 mod4 and u odd. In particular, for \(b_0\ge3\) we have 36|v, with the fixed small prime divisors 5,7,13,19,37,73,109 of \(2^{36}-1\), giving the corresponding seven character tests.

## 5. Exact finite follow-up (modular sieve, not a global closure)

The new verifier exhausts candidate primes \(10000<C\le10^9\) for the a=1, \(b_0\ge3\) chart. It enumerates **all primes** in the two residue classes 37 and253 modulo360 by exact progression sieving using the primes ≤sqrt(bound), and applies:
1. the seven fixed character tests;
2. exact computation of order2 modulo C (complete trial factorization of C−1), the conditions on q and its 3-valuation;
3. all the character tests for the divisors of q;
4. every individual prime p≤100000 with exact order dividing 4q (except 3,C).

Any remaining prime C is passed to the verified PR 243 integer-lattice height reduction (log C<22). The same explicit constants and scales give H<260 and r<10^69, after exact lattice certification for every r survivor with odd u,e, positive even f and r=2 modulo5. A complete bounded comparison for a=1, using v=4 mod16 and c,d odd, tests the resulting endpoint equations. A missing lattice certificate or surviving endpoint is a hard failure. Every prime, character, order and factorization in the modular sieve uses exact integer arithmetic; fpylll only proposes the basis for the separately checked lattice certificate. [Exact CI run 53296674027](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53296674027) succeeded: 1,059,339 prime candidates in the progression range, 16,541 after fixed character tests, 4,609 satisfying the order conditions, 30 after the divisor character tests and individual small-prime tests. All 30 surviving C values then passed the exact endpoint reduction (7,998 four-log certificates and 22,533 exponent pairs, zero hits). Thus C>10^9 throughout the a=1,b≥3 chart.

The unbounded proofs in §§1–4 do not depend on this range. All surviving candidates from the modular sieve are retained until certified; no claim is made for a candidate outside the stated bound. The remaining a=1 high-C chart, bounded-but-unexhausted cases, a>1, even multipliers and higher support ranks are still open.
