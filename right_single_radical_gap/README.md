# Radical-gap rank-six minimal support: exclude the right-single-odd-prime pattern

Continuation of [PR 203](../base_three_modular_closure/README.md) and [PR 199](../singleton_center_elimination/README.md), which eliminate the left-single-odd-prime pattern. We retain the hypotheses of even starts, equal corresponding prime supports, exactly six distinct support primes, and gap equal to the radical. Denote the residue-6 start by \(X\) and residue-0 start by \(Y\), regardless of size. Here the right endpoint has only one odd supporting prime \(r\); the other endpoint has two, as does the center (by the rank-six reduction).

The crossed reciprocity result and squarefree-gap valuations give
\[
 X=2P^c C^d,\quad Y=2^{u+1}P^e C^f,\quad
 X+2=2^{v+1}r^a,\quad Y+2=2r^b,\quad u,v\ge2,\ \min(a,b)=1.
\]
The right odd parts are both \(1\bmod4\). Thus \(r\equiv1\bmod4\): otherwise both \(a,b\) would be even. In particular \(r\ne3\). The general center residue and non-uniform-change lemmas of [PR 197](../squarefree_center/README.md) show that the center primes have residues \(\{1,7\}\) or \(\{7,7\}\) modulo 8, so 3 is not a center prime. Hence \(P=3\). Write the center primes \(s,t\). Our exact system is
\[
 2^v r^a-1=3^c C^d,\qquad r^b-1=2^u3^e C^f,\qquad
 3Cst=|2^v r^{a-1}-r^{b-1}|. \tag{1}
\]
All five odd primes \(3,C,r,s,t\) are distinct. At every support prime the pair of positive valuations has minimum one unless equal to one already; both cannot exceed one.

## 1. Completely eliminate b=1

If \(b=1\), then \(3C\le(r-1)/4\) and \(st\le2r-1\). If \(a\ge3\), (1) would require \(4r^2-1\le 3Cst\le(r-1)(2r-1)/4\), impossible. If \(a=2\), the center congruence \(2r-1\equiv0\bmod st\) and \(2^{v+1}r^2-1\equiv0\bmod st\) imply \(st\mid2^{v-1}-1\). Then
\[
 3Cst\le(r-1)(2^{v-1}-1)/4<2^v r-1,
\]
again impossible.

It remains \(a=b=1\). Now \(3Cst=2^v-1\) is the squarefree product of four odd primes and \(v\) is even. The cyclotomic factor count in PR 196 gives \(v=16\) or \(v=2\ell\) for an odd prime \(\ell\). If \(v=16\), the four primes are 3, 5, 17, 257, none congruent to 7 modulo 8, so the center pattern is impossible. If \(v=2\ell\), every prime other than 3 dividing \(2^v-1\) has order \(\ell\) or \(2\ell\) for 2, hence is 1 modulo \(\ell\). In particular \(C,s,t\equiv1\bmod\ell\). Since \(Y+1=2r-1\) is supported on \(s,t\), \(r\equiv1\bmod\ell\). But \(r-1=2^u3^e C^f\), so \(\ell=3\) (the possibility \(\ell=C\) contradicts \(C\equiv1\bmod\ell\)). Then \(2^v-1=63\), not the required squarefree four-prime product.

Therefore **a=1 and b>1** in every remaining case.

## 2. Bound the structure of b

For \(z\equiv1\bmod4,\ z\ge5\), each multiplication of the exponent in \(r^b-1\) by a prime introduces a new odd prime. For doubling, \(z+1\equiv2\bmod4,\ z+1>2\), and \(\gcd(z-1,z+1)=2\). For an odd prime extension \(h\), the quotient \((z^h-1)/(z-1)\) is odd, greater than \(h\), and by odd-prime lifting would divide \(h\) if supported only on primes dividing \(z-1\). Consequently
\[
 \Omega(b)+\omega_{\rm odd}(r-1)\le2
\]
since \(r^b-1\) has exactly the two odd primes 3 and C.

If \(r\equiv1\bmod3\), then \(3\mid r-1\), so \(b\) is prime and \(r-1\) has exactly one odd prime, namely 3. If \(r\equiv-1\bmod3\), then \(b\) is even; the bound leaves \(2,4,2\ell\) for an odd prime \(\ell\). In the last case \(r-1\) must be a power of 2. The quotient \((r^\ell-1)/(r-1)\) then has an odd prime different from 3, and \(r+1\) has the prime 3. Moreover \((r^\ell+1)/(r+1)\) introduces a new odd prime by the corresponding plus-sign lifting argument (quotient odd, greater than \(\ell\)); it is different from any odd prime of \(r^\ell-1\). This would give at least three odd primes in \(r^{2\ell}-1\), a contradiction. Hence in the latter residue case, only \(b=2,4\) can occur.

## 3. Eliminate all b even

### r=-1 modulo 3, b=4

The prime-factor count forces \(r-1=2^w\) and \(r+1=2\cdot3^e\), because \(r^2+1\) contributes the other odd prime C. Thus \(3^e-1=2^{w-1}\). If \(e>1\) were odd, the odd geometric quotient would exceed one. For even \(e\), the two factors \(3^{e/2}-1,3^{e/2}+1\) are powers of 2 differing by 2, so they are 2 and 4. The only possible bases are \(r=5,17\). The latter gives \((r^2+1)/2=145=5\cdot29\), two odd primes. The former gives \(Y+1=2\cdot5^4-1=1249\), a prime, incompatible with two center primes.

### r=-1 modulo 3, b=2

Since \(r\equiv1\bmod4\), the exponent of 2 in \(r+1\) is one. Also \(v\) is odd from \(2^v r\equiv1\bmod3\), hence \(v\ge3\), and \(3^c C^d\equiv7\bmod8\).

* If \(r-1\) has the odd prime C, then \(r+1=2\cdot3^e\), and \(2^v\equiv1\bmod C\). Because \(v\) is odd, 2 has odd order modulo C and is a quadratic residue, so \(C\equiv1\) or 7 modulo 8. The residue 7 of \(3^c C^d\) forces \(C\equiv7\), \(c\) even and \(d\) odd. The squarefree gap forces \(e=1\), giving \(r=5\), whose \(r-1\) has no odd prime.
* Otherwise \(r=2^w+1\), with \(w\) even, and \(r+1=2\cdot3^e C^f\). If \(w=2\), \(r+1=6\) lacks C; hence \(w\ge4\). Now \(2^v\equiv-1\bmod C\) requires \(C\equiv5\) or 7 (the only residues capable of generating 7 with 3). The residue 7 is impossible: \((2/C)=1\) but \((-1/C)=-1\) and \(v\) odd. Thus \(C\equiv5\bmod8\). The Y odd part \(3^e C^f\equiv3\bmod4\) forces \(e\) odd, but then \(3^e C^f\equiv3\) or 7 modulo 8, whereas \((r+1)/2=2^{w-1}+1\equiv1\bmod8\). Contradiction.

### r=1 modulo 3, b=2

Here
\[
 r-1=2^{u-1}3^e,\qquad r+1=2C^f,\qquad v\text{ even}.
\]
If \(f\ge2\), then \(d=1\), and \(2^v r-1>3C\) forces \(c\ge2\), so \(e=1\). Consequently
\[
 C^f-1=3\cdot2^{u-2}.
\]
For odd \(f>1\), the geometric quotient is odd, greater than \(f\), but would divide \(f\) by 3-adic lifting (C must be 1 modulo 3), impossible. For even \(f\), put \(z=C^{f/2}\). The two even factors \(z-1,z+1\) differ by 2 and have gcd 2, with total odd part exactly 3. The factor of 2-adic valuation one must be 6 (if it were 2, neither possible pair works), so \(z=5\) or 7. Then \(r=49\) or 97; only 97 is prime, with \(C=7\). But \(2^v r\equiv1\bmod7\) would require \(2^v\equiv-1\bmod7\), impossible.

Hence \(f=1,\ C=(r+1)/2\). Modulo C, \(2^v\equiv-1\). With \(v\) even this implies \(C\equiv1\bmod4\); \(v=2\) would force \(C=5,r=9\), not prime, so \(v\ge4\). Now \(3^c C^d\equiv7\bmod8\) forces \(C\equiv5\bmod8\), and \(r=2C-1\equiv1\bmod8\). Since \(2\) is a quadratic nonresidue modulo C and \(v_2(C-1)=2\), the order of 2 modulo C has 2-adic valuation two. Therefore \(2^v\equiv-1\) implies \(v\equiv2\bmod4\).

As \(r<3C\), the gap \(3Cst=|2^v-r|\) cannot have \(2^v<r\). Thus \(X>Y\), \(2^v-r=3Cst\), and \(st\equiv1\bmod8\). Both center primes are 7 modulo 8. The residue-7 center has one even exponent, the residue-1 center has both odd; squarefree-gap valuations and the non-uniform-change lemma force
\[
 X+1=s^{2k}t,\quad Y+1=st^j,\quad j\text{ odd}.
\]
From \(2^v+1=C(2+3st)\) we get \(5\mid2+3st\) (as \(v\equiv2\bmod4\), and \(C\ne5\)), hence \(st\equiv1\bmod5\).

The prime \(r\) is neither 0 nor \(-1\) modulo 5: \(r=5\) violates \(r\equiv1\bmod3\), and \(r\equiv-1\) would imply \(C=5\), already excluded. If \(r\equiv2\), \(X+1=2^{v+1}r-1\equiv0\bmod5\), contradicting \(st\equiv1\). If \(r\equiv3\), \(Y+1=2r^2-1\equiv2\bmod5\) is a nonresidue, whereas \(st^j=(st)t^{j-1}\equiv t^{j-1}\) is a square. If \(r\equiv1\), then \(5\mid r^2-1=2^u3^e C\), but \(C\equiv1\bmod5\). No case survives.

## 4. Eliminate b=3

We are now in \(r\equiv1\bmod3,\ r\equiv1\bmod4,\ b\) odd prime. If \(b=3\), then
\[
 r-1=2^u3^{e-1},\qquad r^2+r+1=3C^f,\qquad e\ge2,\quad c=1.
\]
If \(f\ge2\), then \(d=1\), \(C<r\) from \(C^2\le(r^2+r+1)/3<r^2\), but \(4r-1>3C\), impossible since \(2^v r-1=3C\). Hence \(f=1,\ C=(r^2+r+1)/3\). The case \(d=1\) would give \(2^v r-1=r^2+r+1\), impossible modulo r. Thus \(d\ge2\), and \(2^v r-1=3C^d>r^4/3\), so \(2^v>r^2\).

Now \(3Cst=2^v-r^2\). Multiplying by r and using \(r^3-1=(r-1)3C\) yields
\[
 C^{d-1}=r st+r-1.
\]
Since \(st\le Y+1=2r^3-1\), this gives \(C^{d-1}<2r^4\). With \(C>r^2/3,\ r\ge13\), any \(d\ge4\) is impossible. Thus \(d=2\) or 3. But \(3C\equiv1\bmod r\) and \(C^{d-1}\equiv-1\bmod r\) imply \(r\mid3^{d-1}+1\), namely \(r\mid4\) or \(r\mid10\). Contradiction.

## 5. All remaining b≥5 prime: a forced difference of fourth powers

Now \(r\equiv1\bmod12,\ r\ge13,\ b\ge5\) odd prime, \(v\) even, and
\[
 r-1=2^u3^e,\qquad Q_b=(r^b-1)/(r-1)=C^f.
\]
The exponent \(f\) is odd by the signed Ljunggren square theorem, Theorem 1 of the original 1943 paper ([scan](https://msleziak.com/temp/Ljunggren.pdf#page=1)): the only positive-base exceptions have \(r=3,b=5\) or \(r=7,b=4\), neither allowed. This is the one classical external input in this reduction.

If \(v=2\), then \(r^{b-1}>4\) and \(3Cst=r^{b-1}-4\le(4r-1)(8r-1)<32r^2\), impossible for \(b\ge5,\ r\ge13\). Hence \(v\ge4\). The X odd left part is \(7\bmod8\), so \(C\equiv5\) or \(7\bmod8\). If \(C\equiv7\), \(c\) even forces \(e=1\), and with \(f\) odd the Y odd left part \(3 C^f\equiv1\bmod4\), contradiction. Therefore \(C\equiv5\bmod8\), with \(c,d,e,f\) all odd. Also \(Q_b\equiv C^f\equiv5\bmod8\). For \(r\equiv1\bmod8\), \(Q_b\equiv b\bmod8\); for \(r\equiv5\bmod8\), \(Q_b\equiv 3b-2\bmod8\). In either case \(b\equiv5\bmod8\).

Since \(C\) does not divide \(r-1\), the order of r modulo C is \(b\). As \(2^v r\equiv1\bmod C\), the order of \(2^v\) is also \(b\), odd. The supplementary quadratic law at \(C\equiv5\bmod8\) gives \(v_2(\operatorname{ord}_C(2))=2\), so **4 divides v**.

Put \(n=(b-1)/4\) odd, \(R=r^n\ge r\), \(V=2^{v/4}\). Then \(R\equiv1\bmod4\), \(r^b=rR^4\), and
\[
 3Cst=|V^4-R^4|=|V-R|(V+R)(V^2+R^2),\qquad
 R^4<Q_b<\frac{13}{12}R^4. \tag{2}
\]
The three factors on the right exceed one: if \(R-V=1\), then \(3\mid r-1\) divides a power of 2; if \(V-R=1\), \(r+1\) divides \(V=R+1\) and has a nontrivial odd prime since \(r\equiv1\bmod4\). Both are impossible. The factors are coprime (or simply because the product is squarefree). Moreover all prime divisors of \(V^2+R^2\) are \(1\bmod4\), since V,R are coprime.

### X>Y, V>R

Then \(v\ge4\), \(3Cst\equiv7\bmod8\), so \(st\equiv1\bmod8\) and both center primes are 7 modulo 8. Only C is \(1\bmod4\) among the four gap primes, thus \(V^2+R^2=C\). Since \(C>R^2\), \(C^f=Q_b<(13/12)R^4\) and \(f\) odd imply \(f=1\). Now
\[
 3st=C-2R^2,\quad rR^4-1=(r-1)C,\quad
 Y+1=2rR^4-1=2(r-1)C+1.
\]
Modulo \(st\), these give \(4(r-1)R^2\equiv-1\) and \(2rR^4\equiv1\). Squaring the first and comparing with the second yields the small nonzero resultant
\[
 st\mid 8(r-1)^2-r.
\]
Yet
\[
 st>(R^4-2R^2)/3\ge(r^4-2r^2)/3>8r^2>8(r-1)^2-r>0.
\]
Contradiction.

### X<Y, V<R

Now \(st\equiv7\bmod8\), so choose \(s\equiv7,\ t\equiv1\bmod8\). The crossed center shape is
\(X+1=s t^j=2rV^4-1,\ Y+1=s^{2k}t=2rR^4-1\). The last factor \(V^2+R^2\) in (2) is C, t or Ct.

* It cannot be C: \(R^2<C<2R^2\) and \(f\) odd would give either \(C<Q_b\) for \(f=1\) or \(C^f>Q_b\) for \(f\ge3\).
* It cannot be Ct: the remaining factors \(R-V,R+V\) would be 3 and s in some order; \(R+V>3\), so \(R-V=3\). For \(v\ge8\), \(R-V\equiv1\bmod4\); for \(v=4\), \(V=2\) gives \(R=5\). Both impossible.
* Therefore \(t=V^2+R^2\). Its residue 1 modulo 8 forces \(v\ge8\). The remaining two factors \(R-V,R+V\) are both 1 modulo 4 and multiply to \(3Cs\); they are necessarily C and \(3s\). Thus \(C<2R\). Since \(f\) odd, \(C^f=Q_b>R^4\) and \(R\ge13\), we have \(f\ge5\) (because \(C^3<8R^3<R^4\)). It follows \(C<R\), since \(C\ge R\) would give \(C^f\ge R^5>Q_b\). Therefore
\[
 C=R-V,\qquad 3s=R+V,\qquad t=R^2+V^2.
\]

If \(j\ge3\) then \(t^j>R^6>2rR^4>2rV^4-1\), impossible. If \(j=2\), then \(st^2=2rV^4-1\). For \(V\ge R/2\), \(s=(R+V)/3\ge R/2\ge r/2,\ t>2V^2\), making \(st^2>2rV^4\). For \(V<R/2\), \(s>r/3,\ t^2>16V^4\), also impossible. Thus \(j=1\).

But \(st=2rV^4-1\), \(s<2R/3\), \(t<2R^2\) give \(V^4<(4R^3/3+1)/(2r)<R^4/16\) for \(R\ge r\ge13\) (the last inequality follows from \(rR\ge169\)). Hence \(V<R/2\) and \(C>R/2\). Then
\[
 (R/2)^5<C^f=Q_b<(13/12)R^4,
\]
so \(R<104/3<35\). As \(n\) is odd, \(R=r\) and \(r\equiv1\bmod12\) prime implies \(r=13\) (25 is composite). With \(4\le V<R/2\), the sole power-of-two possibility is \(V=4\). Then \(C=R-V=9\), not prime. Contradiction.

This eliminates the last odd prime \(b\ge5\) branch.

## Conclusion

The right-single-odd-prime pattern is completely excluded under the stated assumptions. Together with PRs 199 and 203, this excludes every even-start, exactly-six-support, squarefree radical-gap match under the preceding rank-six reduction. Odd starts with a squarefree radical gap are already excluded independently by the crossed reciprocity result ([RECIPROCITY.md](../RECIPROCITY.md), Section 1): odd starts have the same residue modulo 8, whereas their radical gap has 2-adic valuation exactly one because the center is even. Consequently **the entire exactly-six-support, squarefree radical-gap (m=1) case is excluded** under the preceding rank-six reduction. Larger support and gaps \(D=mR\) with \(m>1\) remain open; the latter includes squarefree gaps having extra primes outside the common radical, not just nonsquarefree gaps. The original Erdős 850 problem remains open.

The accompanying Lean checks isolate the arithmetic resultants, finite certificates and residue implications; the full preceding structural reduction and cited classical theorem remain written arguments rather than a single kernel-checked theorem.
