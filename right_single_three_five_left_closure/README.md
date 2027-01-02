# Complete the 3-and-5-left case by a primitive-order contradiction

Follow-up to [PR 230](../right_single_three_five_left_nonsquare/README.md) under the rank-six odd-m right-singleton pattern with exactly one external prime \(p\ne5\). Both 3 and 5 are left primes. Retain
\[
 X/2=3^c5^d,\quad r-1=2^u3^e5^f,\quad
 X+1=s^i t^j,\quad Y+1=2r-1=s^k t^h,\quad
 Z=2^wr^\eta,\ v=2w,\ a=2\eta+1 .
\]
The exponents c,d,e are odd, w even, η odd; \(r\equiv1\bmod3,5,\ r\ge61\). The gap is \(D=2r(Z^2-1)\) with five distinct primes \(3,5,s,t,p\) in \(Z^2-1\).
PR 230 proves \(Y+1\) nonsquare and that both center primes are 1 modulo3 and quadratic residues modulo5. The center residues modulo8 are \(\{1,7\}\) or \(\{7,7\}\). It reduces the remaining possibilities to w=2 when 5 is in plus, or \(4\mid w\) with \(Z+1=p\) prime when 5 is in minus. We close them both.

## 1. When w=2, both small-prime gap valuations equal one

Write
\[
 \alpha=\nu_3(Z^2-1)=\nu_3(Z-1),\qquad
 \gamma=\nu_5(Z^2-1)=\nu_5(Z+1).
\]
Here v=4 and \(r\equiv1\bmod3,5\). If the two corresponding endpoint exponents at q=3 or 5 differ, PR 215's exact left valuation (2) gives the gap valuation \(1+\nu_q(v)=1\), without an assumption about the position of p. If they agree, their common exponent is at most one since its prime power divides \(2^v-1=15\). Thus it suffices to rule out strictly larger gap valuations at an equal-exponent prime.

### 3 cannot have excess gap valuation

Suppose \(\alpha>e\). Then c=e=1. Because the X left odd part exceeds the Y odd part, d>f; at 5 the exact unequal-exponent rule gives f=1. Thus \(r=15\cdot2^u+1\), and d odd. Since both halves have the same squareclass 15 if u even, the Pell descent of PR 220 forces u odd.

Modulo9 the identity \(16r^a-1=3\cdot5^d\), with d odd, gives
\[
 6+6a2^u\equiv6\bmod9,\qquad 3\mid a.
\]
Hence \(\eta=1\bmod3\). But \(\alpha>e=1\) implies
\[
 Z-1=4r^\eta-1\equiv3+6\eta2^u\equiv0\bmod9.
\]
This gives \(\eta2^u=1\bmod3\) and u even, contradiction.

### 5 cannot have excess gap valuation

Suppose \(\gamma>f\). Then d=f=1, c>e, and the same exact rule at 3 gives e=1. Again \(r=15\cdot2^u+1\), and the shared squareclass Pell obstruction forces u odd. Here \(16r^a-1=5\cdot3^c\). Modulo16 the left side is 15, so \(3^c=3\bmod16\) and \(c=1\bmod4\). In particular
\[
 3^{c-1}=1\bmod5 .
\]
Now the exact difference at the left endpoint is
\[
 15(3^{c-1}-2^u)=r(Z^2-1).
\]
Since \(\gamma>f=1\), this forces \(3^{c-1}=2^u\bmod5\), i.e. \(2^u=1\bmod5\). Hence 4 divides u, contrary to u odd.

We conclude **\(\alpha=\gamma=1\)** for any w=2 match in this branch.

## 2. Contradiction for w=2 via the order at r

Exactly one base factor contains p, and the other is supported entirely on common primes. By PR 227's p-free-factor lemma, some supporting prime in that factor has gap valuation strictly greater than its Y valuation and therefore has equal X and Y valuations. By Section 1 this cannot be 3 or 5. Thus it is a center prime, which we may call t. Write its gap valuation \(\delta=h+q,\ q>0\). Its X exponent also equals h, so the other center exponent grows strictly, \(i>k\); set \(n=i-k\).

**n is odd**: if the center residues are 7 and 1, the 7-prime has odd X exponent and even Y exponent, cannot be the unchanged t, and is the growing s. If both are 7, nonsquare Y forces both Y exponents odd, and X requires different parities. The unchanged t thus has odd exponent and the growing s has even X exponent, odd Y exponent. Either way n is odd.

Because \(\nu_s(D)=k\), subtracting the two center terms and cancelling \(s^k t^h\) gives the exact equation
\[
 s^n-1=2r\,3^\alpha5^\gamma t^q p^\ell
       =2r\,3\cdot5\,t^q p^\ell ,
 \qquad \ell\ge1 .
\]
All indicated odd primes are distinct. By \(n\) odd and \(q_0-1=2\) or 4 for \(q_0=3,5\), any divisibility \(q_0\mid s^n-1\) requires \(s=1\bmod q_0\). LTE gives
\[
 1=\nu_{q_0}(s^n-1)=\nu_{q_0}(s-1)+\nu_{q_0}(n),
\]
so neither 3 nor 5 divides n. On the other hand \(r\mid s^n-1\), so the multiplicative order of s modulo r divides n and \(r-1=2^u3^e5^f\). Since n odd and coprime to 3,5, that order is one. But positive \(s<r\): s divides \(2r-1\) along with the other center prime t≥3, so \(s\le(2r-1)/3<r\). Thus \(s=1\bmod r\) is impossible.

This excludes all w=2 possibilities, irrespective of the location or multiplicity of p.

## 3. Contradiction for the pure external prime plus

PR 230 already proves that for \(4\mid w\), the plus factor is the prime \(p=Z+1\) itself and minus contains all four supporting primes. One center t has strictly surplus gap valuation and is unchanged between X and Y; the other center s grows. Exactly as in Section 2, put \(q=\delta-h>0,\ n=i-k>0\) odd. The difference identity is now
\[
 \boxed{s^n-1=2r\,3^\alpha5^\gamma t^q p,\qquad p-1=Z=2^w r^\eta.}
\]
Again 3 and 5 divide \(s-1\) because n odd. Both r and p exceed s: the first inequality was proved above, the second is immediate from p=Z+1>2r. Since \(s^n=1\bmod r,p\), their orders both exceed one. The order modulo r divides \(r-1=2^u3^e5^f\) and n odd, so at least one of 3 or 5 divides n. The order modulo p divides \(p-1=2^w r^\eta\) and n odd, so r divides n.

Now invoke the [Bang–Zsigmondy primitive-divisor theorem](https://zenodo.org/records/2131326) in its usual order form: for every divisor \(d>1\) of n there is a prime factor of \(s^d-1\) with exact order d. Here s>1 and d odd>1, so none of the exceptions (order two or base two/order six) applies. Those primes are pairwise distinct and divide \(s^n-1\), but none divides \(s-1\). Since 3 and 5 already divide \(s-1\), the only possible distinct primitive primes are r,t,p. Consequently
\[
 \tau(n)-1\le3,\qquad r\mid n,\qquad (3\mid n\text{ or }5\mid n),
\]
and the divisor-count bound forces \(n=rq_0\) for \(q_0=3\) or \(5\), with each exponent one.

The divisor \(rq_0=n\) has a primitive prime \(L\) of order \(n\), whose order therefore implies \(n\mid L-1\). It cannot be r, since \(n>r-1\). It cannot be p, since \(q_0\nmid p-1=2^w r^\eta\). It cannot be 3 or5 because they divide \(s-1\). Hence \(L=t\), giving
\[
 t\equiv1\bmod{rq_0},\quad t\ge rq_0+1>r .
\]
But t divides \(2r-1\) alongside s≥3, hence \(t<r\). Contradiction.

**Theorem.** Under the rank-six odd-m right-singleton reduction b=1 with exactly one external prime other than 5, **both 3 and 5 left is impossible** for arbitrary primes and exponents. Combined with PRs 228–229, only both 3 and 5 at the center remains in the one-external-prime case. The new decisive mechanism is the odd center exponent difference, which controls orders at r and the pure external prime p simultaneously; the primitive-divisor budget forces an impossible order at the other center prime.

The parity/valuation implications, quotient identities and finite divisor-budget transfer are verified by isolated Lean lemmas; the prior structural proof, LTE and the classical primitive-divisor theorem are explicit written inputs. No solution of the remaining both-center case or the full #850 is claimed.
