# Arbitrary odd radical multiplier: left-single endpoint

Partial extension of PRs 196–205. Let a hypothetical Erdős #850 match have exactly six distinct support primes, and assume the common radical \(R_0\) satisfies \(D=|Y-X|=mR_0\) with **m odd**. No upper bound on m or on any exponent is assumed. The rank-six reduction and prime-power exclusion give the support pattern considered here:
\[
 X=2r^a,\quad Y=2^{u+1}r^b,\quad
 X+2=2^{v+1}P^c Q^d,\quad Y+2=2P^eQ^f,
\]
with distinct odd primes \(r,P,Q,s,t\); \(X+1,Y+1\) both have exactly the primes \(s,t\). Here the left endpoint has one odd supporting prime. The original crossed reciprocity theorem (RECIPROCITY.md) applies because \(v_2(D)=1\): name \(X\equiv6,Y\equiv0\pmod8\), then \(u,v\ge2\), \(r\equiv3\pmod4\), and \(a,b\) are odd. These conclusions use no squarefree-gap assumption.

## 1. Square-center obstruction independent of m

**Theorem.** \(Y+1\) cannot be a square, for any odd m.

Suppose \(Y+1=z^2\), with z an odd integer greater than one. Then
\[
 (z-1)(z+1)=2^{u+1}r^b.
\]
The two factors have gcd 2, one has 2-adic valuation one, the other u. As r is odd it occurs in exactly one factor. If r occurred in the factor of higher 2-adic valuation, the other factor would equal 2. This would give z=3 and the higher factor equal to 4, with no odd prime, contradiction. Consequently
\[
 \{z-1,z+1\}=\{2^u,2r^b\},\qquad r^b=2^{u-1}\pm1.
\]
For odd \(b>1\), each of \(r^b-1\) and \(r^b+1\) is the corresponding \(r\pm1\) times an odd geometric (respectively alternating geometric) sum greater than one. Neither can be a power of two. Hence \(b=1\).

If \(u=2\), primality forces \(r=3\); then \(Y=24\) and \(Y+1=25\) is supported on just one prime. If \(u\ge3\), then \(r\equiv3\bmod4\) forces the minus sign:
\[
 r=2^{u-1}-1,\qquad z=2^u-1.
\]
If \(r=3\), this means \(u=3\), giving \(Y=48,\ Y+1=49\), again one prime.

Now \(r\ne3\). A matching triple always has \(X\equiv Y\bmod3\), because the same position is divisible by 3. Since \(a,b\) are odd and \(3\nmid r\), this implies \(2^u\equiv1\bmod3\) and u is even. Put \(u=2j\), \(j\ge2\). The coprime odd integers \(2^j-1,2^j+1\) are both greater than one and multiply to z, which has exactly two distinct prime divisors. Thus each is a prime power, and one is a power of 3.

* If j is even, \(2^j-1=3^h\). For \(j\ge4\) this is impossible modulo 8, since powers of 3 are 1 or 3 modulo 8. Therefore \(j=2,u=4,r=7\). But \(Y+2=226=2\cdot113\), contradicting the two-odd-prime right support (113 is prime).
* If j is odd, \(j\ge3\) and \(2^j+1=3^h\). Reduction modulo 8 forces h even. Both \(3^{h/2}-1\) and \(3^{h/2}+1\) are then powers of 2 differing by 2, so they equal 2 and 4. Thus \(h=2,j=3,u=6,r=31\). But \(5\mid Y+2=3970\), whereas \(X+2=2(31^a+1)\equiv4\bmod5\) for every a. Contradiction.

This eliminates the square center with no bound on a, b, u, v or m.

## 2. Recover the center residue restriction for arbitrary odd m

Both centers are odd, with residues 7 and 1 modulo 8 respectively. For any odd support prime, its even powers are 1 modulo 8. The unit group modulo 8 has four elements, all of order at most two. If the two center prime residues are distinct nonidentity elements, independence in this group implies that residue 1 can occur only when both exponents are even. This would make \(Y+1\) a square, which Section 1 excludes. If the two residues are identical, they must both be 7 to generate residue 7. If one is 1, the other must be 7. Hence
\[
 \{s\bmod8,t\bmod8\}=\{1,7\}\text{ or }\{7,7\}.
\]
In particular \((2/s)=(2/t)=1\). Also 3 is **not** a center prime. The proof no longer requires that every minimum valuation be one, or that center multiplicities change in a crossed pattern.

For \(r\ne3\), 3 must therefore occur at the right endpoint, so relabel \(P=3\) and \(r\equiv-1\bmod3\). In fact if \(a>1\) then a is an odd prime, \(r+1=2^v3^c\) (where the exponent of 3 here means its valuation in r+1), and the other right prime Q has order \(2a\) for r modulo Q. Indeed, the elementary odd-exponent chain argument in PR 197, §4, bounds \(\Omega(a)+\omega_{\rm odd}(r+1)\le2\). This argument depends only on the support of \(r^a+1\), not on m. For \(r=3,a>1\), the same argument gives a prime or prime square, with \(a\equiv1\bmod4\) from the right odd part modulo 4. For \(r=3,a=1\) the right endpoint is a power of 2 and impossible.

## 3. A mandatory external odd-multiplicity prime in entire orientation families

**Theorem.** In this left-single pattern with odd m, every other odd support prime is a quadratic residue modulo r. If \(r\ne3\), either \(Y<X\) or \(b>a\) forces a prime \(\ell\nmid R_0\) with **odd** valuation in m and \((\ell/r)=-1\).

For each odd right prime p, \(r^a\equiv-1\bmod p\) and a odd imply \((r/p)=(-1/p)\). For each center prime p we instead have \(2r^a\equiv-1\bmod p\), but \((2/p)=1\) by Section 2, so the same equality follows. Quadratic reciprocity with \(r\equiv3\bmod4\) gives \((p/r)=1\) for all four primes. This is independent of their valuations and of any extra prime divisors of D.

Let \(a\ne b\) and put \(n=\min(a,b)\). Since \(2^u\) is a unit modulo r, the gap has exact r-adic valuation n and
\[
 L=\frac{D}{2r^n}
 =\left|2^u r^{b-n}-r^{a-n}\right|,\qquad r\nmid L .
\]
When \(r\ne3\), u is even as proved above. If \(Y<X\), necessarily \(a>b\) and \(L\equiv-2^u\bmod r\), a nonresidue. If \(b>a\), necessarily \(Y>X\) and \(L\equiv-1\bmod r\), also a nonresidue. Factor L. By multiplicativity of the Legendre symbol, at least one of its prime factors has negative symbol and odd valuation. None can be one of the four other support primes, none is r (L is coprime to r), and L is odd. It is therefore external to \(R_0\). Its valuation in D equals its valuation in m.

Consequences:

* For every odd m whose external prime divisors all occur to even exponent (including **arbitrarily large m supported entirely on \(R_0\)**), this whole pattern with \(r\ne3\) requires \(X<Y\) and \(a\ge b\). In particular all \(b>a\), and all inverse size orientations, are excluded simultaneously, with no height bound.
* If \(a>b\), \(X<Y\), the proof gives positive symbol rather than a contradiction; it is not sufficient for elimination.
* For \(r=3\) the same reasoning still forces an external nonresidue prime when \(b>a\). When \(a>b\), it forces one if \(Y<X\) with even u, or \(X<Y\) with odd u. For \(a=b\) the r-adic valuation of D can exceed a, so the above unit reduction must not be used.

Here “external” means outside the common radical, not outside the entire gap. No claim is made that every m must have an external prime, or that every rank-six branch is solved. In particular arbitrary even m, the right-single pattern, and larger support remain open.

## 4. Two different external primes, and an exact order at the new right prime

Suppose \(a>b,\ u\) even and \(X<Y\). Put \(j=u/2,\ k=(a-b)/2>0\). The gap unit from Section 3 has the exact coprime decomposition
\[
 L=(2^j-r^k)(2^j+r^k).
\]
Both factors are positive odd integers. A common prime would divide both \(2^{j+1}\) and \(2r^k\), impossible. Both reduce to \(2^j\) modulo r. If \(r\equiv3\bmod8\) and \(u\equiv2\bmod4\), then j is odd and \((2/r)=-1\), so **both factors are quadratic nonresidues modulo r**. Section 3 shows that every support prime other than r is a residue. Hence each factor contains an external prime having negative Legendre symbol and odd valuation. Since the two factors are coprime, these primes are different.

This strengthens the obstruction: for these congruences, m must have **at least two distinct external primes of odd valuation**, even if m has arbitrarily large repeated support factors. In particular with at most one external prime of odd valuation, \(a>b,X<Y,r\equiv3\bmod8,u\) even force \(4\mid u\). This includes \(r=3\) in the even-u branch.

There is also a useful exact order constraint for the surviving \(r\ne3,a>b\) orientation. Section 2 gives a odd prime and \(\operatorname{ord}_Q(r)=2a\). Since \(0<b<a\), \(\gcd(a,b)=1\) and \(\gcd(2a,a-b)=2\). The right endpoint \(Y+2\) gives \(2^u r^b=-1=r^a\bmod Q\), so
\[
 2^u\equiv r^{a-b}\pmod Q,\qquad
 \operatorname{ord}_Q(2^u)=a.
\]
Thus Q is a primitive-order prime for this power of 2, not a prime divisor of \(2^u-1\). If \(e=\operatorname{ord}_Q(2)\), then \(e/\gcd(e,u)=a\); in particular \(v_a(e)=v_a(u)+1\). This necessary relation holds regardless of external prime content or multiplicities. It does not by itself give a contradiction.

## Verification

The elementary factorization and residue checks are isolated in Lean. The arguments using prime factorization, earlier rank-six reduction, powers of 2 and 3, and quadratic reciprocity are stated explicitly; the entire theorem is not claimed to be kernel-formalized. The separate audit enumerates all possible modulo-8 center residue pairs and parity masks, including the square-center exceptions, and the final finite charts. Independent human review and priority assessment are pending.
