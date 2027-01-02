# External 5: primitive center exponents and the odd determinant

Continuation of [PR 243](../right_single_external_five_variable/README.md), under the existing exact-six-support, odd-m right-singleton reduction b=1. We do not assume any count of external primes. Retain the equations
\[
 P=X+1=s^i t^j=2\cdot3^cC^d+1,\qquad
 Q=Y+1=s^k t^l=2^{u+1}3^eC^f+1=2r-1
\]
with positive exponents; c,d parities determined by C=5 or7 mod8, d odd, e odd, f even positive, r=1 mod12, r=2 or4 mod5. PR 243 gives C>10,000, v>120, gcd(a,v)=1, and
\[
 3^c C^d+1=2^v r^a,\quad
 r-1=2^u3^e C^f.
\]
Both center primes are 1 mod3; identify s as 7 mod8 and t as 1 or7 mod8. We have P=7 mod8, Q=1 mod8 and Q nonsquare.

## 1. Both center exponent pairs are primitive

A factorization argument used in PR 243 also applies to the two centers. Suppose \(W=1\bmod3,\ W>1\), and \(\ell\) is an odd prime with \(W^\ell-1\) supported on \(\{2,3,C\}\), where C is present. If \(C\mid W-1\), the odd geometric sum \(F=(W^\ell-1)/(W-1)\) has all its prime factors dividing W−1. For a common prime p we have \(F=\ell\bmod p\), hence p=\(\ell\). Since \(\ell\mid W-1\), the binomial expansion gives \(F=\ell\bmod\ell^2\); a pure \(\ell\)-power would thus equal \(\ell\), contradicting \(F>\ell\). Therefore C does not divide W−1. Then F is \(C^{\text{exponent}}\) if \(\ell\ne3\), or \(3C^{\text{exponent}}\) if \(\ell=3\) (the 3-adic valuation of F is exactly one in the latter case).

**X center.** Suppose a prime \(\ell\mid\gcd(i,j)\). Since \(P=7\bmod8\), \(\ell\) is odd. Take \(W=s^{i/\ell}t^{j/\ell}\), so W=1 mod3 and W=7 mod8. From \(W^\ell-1=2\cdot3^cC^d\), the preceding argument gives \(F=C^d\) or \(3C^d\). But the alternating residues of W modulo8 give \(F=1\bmod8\), whereas d odd and C=5 or7 mod8 give \(C^d=5,7\bmod8\) and \(3C^d=7,5\bmod8\). Impossible. Thus gcd(i,j)=1.

**Y center.** Suppose \(\ell\mid\gcd(k,l)\) is prime; Q nonsquare makes \(\ell\) odd. Take \(W=s^{k/\ell}t^{l/\ell}\). Apply the same factorization to \(W^\ell-1=2^{u+1}3^eC^f\).
* If \(\ell>3\), then \(F=C^f\) is a square because f is even. By [Ljunggren's square geometric-sum theorem, 1943](https://msleziak.com/temp/Ljunggren.pdf) (also formulated in [Bugeaud–Hanrot–Mignotte, equation (1)](https://journals.msp.org/mscand/article/download/659/658)), the only positive-base solutions for length >2 have (W,length)=(3,5),(7,4). W here contains two distinct primes ≥7, so impossible.
* If \(\ell=3\), then \(W^2+W+1=3C^f\) and \(W-1=2^{u+1}3^{e-1}\). Put \(z=C^{f/2}\), \(b=(2W+1)/3\). Then \(4z^2-3b^2=1\). As in PR 222, the positive Pell solutions are \(T_n+U_n\sqrt3=(2+\sqrt3)^n\); \(T_n=2z\) even forces n odd, and W>1 forces \(n=2h+1,\ h\ge1\). The addition formula \(U_{2h+1}-1=2U_hT_{h+1}\) gives \(W-1=3U_hT_{h+1}\). Hence \(T_{h+1}\) is supported on 2 and3. But the trace recurrence \(T_{n+2}=4T_{n+1}-T_n,\ T_0=1,T_1=2\) makes \(T_n=2^n\bmod3\), and \(T_{n+2}=-T_n\bmod4\) makes 4 never divide T_n. For n≥2 the trace is ≥7, contradiction. Thus gcd(k,l)=1.

This gives two primitive, nonparallel center exponent vectors. It is an elementary result except for the square geometric-sum theorem; the Pell identity is the already-used classical one.

## 2. The determinant is odd and has restricted valuations

Define the **signed center determinant** \(\Delta=il-jk\); this is not the gap D. When s=7,t=1 modulo8, i,l are odd and k even; when both primes are 7 modulo8, i+j is odd and k,l both odd (Q nonsquare). In either case \(\Delta\) is odd and nonzero.

The identities
\[
 s^\Delta=P^l/Q^j,\qquad t^\Delta=Q^i/P^k
 \tag{2}
\]
hold in the rational multiplicative group, hence also for the units in any modulus considered below. Write \(n=|\Delta|\).

**Unequal-valuation lemma.** Let p be an odd prime, p∤st, with \(\alpha=\nu_p(P-1)\ge1,\ \beta=\nu_p(Q-1)\ge1,\ \alpha\ne\beta\). Then
\[
 \nu_p(n)\le\min(\alpha,\beta)-1. \tag{3}
\]
If α<β, one of k,l is a p-unit by gcd(k,l)=1; the corresponding identity in (2) gives exactly valuation α for \(s^\Delta-1\) or \(t^\Delta-1\) (raise the endpoint divisible precisely by p^α to the exponent that is a p-unit, and reduce modulo \(p^{\alpha+1}\)). For α>β instead use one of i,j, by gcd(i,j)=1. In either case if z is the selected prime, \(\operatorname{ord}_p(z)\mid n\), and the elementary odd-prime lifting formula yields
\[
 \nu_p(z^n-1)=\nu_p(z^{\operatorname{ord}_p(z)}-1)+\nu_p(n)\ge1+\nu_p(n).
\]
Replacing a negative Δ by n does not change the valuation, since z is a p-unit. This proves (3). In particular
\[
 \nu_C(\Delta)\le\min(d,f)-1,\qquad
 \nu_3(\Delta)\le\min(c,e)-1\quad(c\ne e).
 \tag{4}
\]
Here d≠f always as d odd and f even. For d=1 this immediately gives \(C\nmid\Delta\).

## 3. If C does not divide the determinant, the center has high 3-primary order

Since P=Q=−1 mod r, (2) gives \(s^\Delta,t^\Delta\in\{1,-1\}\bmod r\). Thus the orders of both center primes divide \(2n\) and r−1. If \(C\nmid n\), the prime support \(r-1=2^u3^eC^f\) and odd n give
\[
 \operatorname{ord}_r(s),\operatorname{ord}_r(t)\mid 2\cdot3^m,\quad
 m=\min(e,\nu_3(n)).
 \tag{5}
\]
Consider their images in the group of nonzero residues mod r modulo the subgroup \(\{1,-1\}\); this is a cyclic group, and their images generate a subgroup of order dividing \(3^m\).

**Rectangle injection.** Each monomial \(s^x t^y\) with \(0\le x\le k,\ 0\le y\le l\), excluding the corner (k,l), is at most \((2r-1)/7<r/2\), because at least one factor s or t is removed from Q. Distinct monomials are distinct integers (unique factorization) and cannot be congruent or negatives modulo r. Thus their images modulo sign are all distinct, and
\[
 (k+1)(l+1)-1\le 3^m. \tag{6}
\]
Each s,t is between 2 and r/2, in fact at most \((2r-1)/7\), so neither has order 1 or2. If m=0 this is already impossible. If m=1, (6) forces k=l=1; each center prime has order3 or6. Two distinct order-3 roots have sum −1 mod r, two order-6 roots sum 1 mod r; both impossible since s+t≤2(2r−1)/7<r−1 and s+t>1. One of each order means t is the negative of either s or the other root −1−s of \(x^2+x+1\), so either s+t=r or t=s+1 (up to names). The first is impossible by size, the second by odd primality. Consequently
\[
 \boxed{C\nmid\Delta\ \Longrightarrow\ m\ge2,\ 9\mid\Delta,\ e\ge3,\ c\ge3,\ 9\mid v}.
 \tag{7}
\]
Indeed e is odd; if c≠e, (4) and m≥2 force both c,e≥3, while equality gives the same. From (1) we have \(3^{\min(c,e)}\mid2^v-1\), and for even v the ordinary LTE formula gives \(\nu_3(2^v-1)=1+\nu_3(v)\), so 9|v.

We also have the individual bounds \(k,l<2\cdot3^{m-1}\). For example if the 3-primary order of s is exactly \(3^b\) with 1≤b≤m, then r divides \(\Phi_{3^b}(s)\) or \(\Phi_{2\cdot3^b}(s)\), each of the form \(s^{2q}\pm s^q+1,\ q=3^{b-1}\). If \(k\ge2q\), then \(s^{2q}\le(2r-1)/7<r/3\), making the positive polynomial <r, a contradiction. Similarly for t.

For d=1, all of (7) hold; PR 243 already gives c>e and \(e=1+\nu_3(v)\). Also \(\nu_3(n)\le e-1\) by (4), a stricter bound on the center subgroup. Thus d=1,e=1 is excluded without any height or external-prime-count bound.

## 4. The smallest remaining order m=2

Assume \(C\nmid\Delta,\ m=2\). The subgroup generated by s,t modulo sign has precisely order9: order≤3 was just excluded. Inequality (6), k,l≥1 and gcd(k,l)=1 yield the pairs (1,1), (2,1), (3,1), (4,1) and their reversals. We show that only (1,1) can remain, using exact size comparisons, not a prime-height scan.

For the other pairs reorder the two center primes to write \(s^k t=2r-1\), with k=2,3,4. Then in the cyclic group modulo sign, \([t]=[s]^{-k}\), and \([s]\) generates a group of order9. In particular \(r\mid s^6+\eta s^3+1\) for some \(\eta=\pm1\).

* **k=4.** We have \(t=\pm s^5\bmod r\). If \(s^5<r/2\), then as t<r/2 the only possible sign congruence would be t=s^5, impossible for a prime. Therefore \(r\le2s^5\), and \(t=(2r-1)/s^4<4s\). Write \(s^5-\epsilon t=M r,\ \epsilon=\pm1,\ M>0\). Then \(M<2s/t+2/s^4<2s/7+1\), and
\[
 s^4(2s-Mt)=M+2\epsilon t.
\]
The right side has absolute value <9s+1<s^4, so it is zero, giving t|2s, impossible. The same proof excludes the saturating pair \(k=(3^m-1)/2,\ l=1\) for any m≥2 when the full sign-subgroup has order \(3^m\).

* **k=3.** We have \(t=\pm s^6\bmod r\). The same comparison gives \(r\le2s^6\), hence \(t<4s^3\). Here \([t]\) has order3, so \(r\mid t^2+\delta t+1,\ \delta=\pm1\). Set \(M=(t^2+\delta t+1)/r>0\). Since \(r=(s^3t+1)/2\) and t<4s³, we have \(M<(2t+2+2/t)/s^3<9\), hence M≤8. The exact equality \(2(t^2+\delta t+1)=M(s^3t+1)\) gives \(t\mid M-2\). Since t≥7 and \(1\le M\le8\), we have M=2. Thus \(t=s^3-\delta\) is even, impossible.

* **k=2.** Here \([t]=[s]^7\), and the order-9 polynomial gives \(s^7=-\eta s^4-s\bmod r\). Consequently t is congruent up to sign to the positive composite \(s^4+s\) or \(s^4-s\). As above the composite cannot be <r/2, hence \(r\le2(s^4+s)\) and \(t<4(s^2+1/s)<5s^2\). Also \([t]^3=[s]^3\); factoring the difference or sum of cubes (s±t is nonzero and of absolute value <r) gives \(r\mid Q_0=s^2+\delta st+t^2\) for some \(\delta=\pm1\). Thus \(s^2 t+1\le2Q_0\). Since t≥7 and s≥7, dividing by t yields \(t>(5/14)s^2-s\ge(3/14)s^2\). Put \(M=Q_0/r\); using t<5s² gives \(0<M<2/t+2/s+2t/s^2<11\). The exact equality yields \(t\mid2s^2-M\). Let \(q=(2s^2-M)/t\), a positive integer ≤9, by the lower bound on t. Eliminating t gives
\[
 (Mq-4)s^2-2\delta q s+2M-q^2=0.
\]
If Mq=4, the three factor pairs (1,4),(2,2),(4,1) force s<7 by direct substitution. Otherwise \(s^2\le18s+101\) because M≤10, q≤9. This implies s≤22. Then \(r=(s^2t+1)/2<(5s^4+1)/2<600000\), whereas \(C>10000,\ f\ge2\) give \(r-1\ge12C^2\). Contradiction.

Hence
\[
 \boxed{C\nmid\Delta,\ m=2\ \Longrightarrow\ k=l=1}
\]
and both center primes must be 7 modulo8. In particular for d=1,e=3, (4) and (7) force m=2, so the only minimal case left is
\[
 Y+1=st=2r-1,\qquad s^6+\eta s^3+1=0\bmod r,
 \qquad t^3-s^3=\eta\bmod r.
\]
The last congruence follows by multiplying the order-9 polynomial by \(t^3\), using st=−1 mod r. This remaining two-prime case is **not** excluded here.

## 4.1. A uniform improvement for every 3-primary order

In fact the preceding small-order mechanism generalizes whenever one Y center exponent is 1. Let the sign-subgroup generated by s,t have **exact order** \(N=3^b=3K\), \(b\ge2,\ K=3^{b-1}\), and write \(s^k t=2r-1\). Then [s] generates that subgroup and \([t]=[s]^{-k}\), while the rectangle gives \(2k+1\le N\). We claim
\[
 5k<4K+2. \tag{8}
\]
If k>K, set \(j=N-2k\ge1\). Now \(t=\pm s^{k+j}\bmod r\). This composite cannot be <r/2, so \(t<4s^j\). Writing \(s^{k+j}-\epsilon t=M r\) gives \(M<2s^j/7+1\) and
\[
 s^k(2s^j-Mt)=M+2\epsilon t.
\]
But \(|M+2\epsilon t|<9s^j+1<s^k\) because \(k-j=3(k-K)\ge3\) and s≥7. Hence \(t\mid2s^j\), impossible. If k=K, then \(t=\pm s^{2K}\bmod r,\ t<4s^K\), and [t] has order3. Exactly the k=3 argument from §4 (with \(S=s^K\)) yields \(t=S\pm1\), impossible by parity.

Thus k<K, say \(k=K-q,\ q\ge1\). We have \(s^{2K}+\eta s^K+1=0\bmod r\) for some sign η (the two possible orders of s are N and 2N), so \(t\) is congruent up to sign to the positive composite \(s^{K+q}\pm s^q\). Consequently \(r\le2(s^{K+q}+s^q)\) and \(t<4s^{2q}(1+s^{-K})<(9/2)s^{2q}\). Also \([t]^3=[s]^{3q}\), so r divides a nonzero integer \(t^3\pm s^{3q}\) (primality and distinctness ensure nonzero). If \(K\ge5q+2\), then using \(r>s^{K-q}t/2\),
\[
 \frac{t^3}{r}<\frac{81}{2}s^{5q-K}\le81/98,
 \qquad
 \frac{s^{3q}}{r}<\frac{2}{7}s^{4q-K}\le2/2401.
\]
Their sum is <1, impossible. Therefore \(K<5q+2\), equivalent to (8). This improves the generic rectangle bound for unit center exponents at arbitrary order, not merely order9. If both exponents exceed 1, the rectangle already gives \(k,l<K\). The exceptional order-nine pair k=2 is separately excluded in §4 by the quadratic comparison.

## 5. The complementary C|determinant branch has an effective bound

Let \(H=\log(2^v r^a)\), \(h=1+\log(2H)\). The general double-Matveev bound of PR 243 says
\[
 \log r<4\cdot10^{11}(\log C)h,\quad
 H<1.2\cdot10^{25}(\log C)^2h^2.
\]
For s,t≥7, \(\log s,\log t>1\). Each of the two products appearing in \(|\Delta|\log s\log t\) is bounded by \(\log P\log Q\). Since \(\log P<2H,\log Q<2\log r\), we get \(n<4H\log r\le4H^2\). If C|n, then \(\log C<2h\), giving
\[
 H<4.8\cdot10^{25}h^4.
\]
It follows \(H<10^{34}\): with hypothetical \(H=10^{34}y^4,\ y\ge1\), one has \(h<84+4(y-1)\le84y\), while \(4.8\cdot10^{25}\cdot84^4<10^{34}\). This also gives \(C<4H\log r<4\cdot10^{34}\cdot4\cdot10^{11}\cdot168\cdot84<3\cdot10^{50}\). These are explicit finite but not exhaustively checked bounds, independent of Wieferich behavior.

Combining PR 243, **any unbounded family in the remaining chart has \(C\nmid v\Delta\), e,c≥3, 9|v and 9|Δ**, and the order and rectangle constraints above. For d≥3, such a C must be Wieferich. More precisely write \(w=\nu_C(2^{C-1}-1)\) (also the valuation at the order of 2). If \(C\nmid v\), then \(\nu_C(2^v-1)=w\). The equation \(3^cC^d=(2^v-1)+2^v(r^a-1)\) and LTE imply:
* d<f forces w=d, odd ≥3 for d≥3: a higher-order Wieferich prime;
* if w=2 and d≥3 then \(f+\nu_C(a)=2\), so f=2 and C∤a.

These are restrictions, not a proof of finiteness of the set of Wieferich primes. The last rank-six odd branch, the even-m case and higher ranks remain open. The new center-determinant route identifies concrete minimal charts without increasing the prior bounded prime search.

## Verification record

[Lean run 53290399915](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53290399915) passed 17 named arithmetic lemmas (including the first-order binomial lift, parity, exact rectangle pattern enumeration, low-order algebraic elimination, and height cutoff), with standard/no axioms and no sorryAx or trustCompiler. Classical geometric-sum and Pell inputs, the valuation-transfer argument and the general order bound (8) are written proofs, not all kernel-formalized. Independent human review is pending.
