# Close the last one-external-prime case: both 3 and 5 at the center

Continuation of [PR 231](../right_single_three_five_left_closure/README.md). Under the established exact-six support, odd-m right-singleton reduction b=1 with exactly one external prime \(p\ne5\), all cases except 3 and 5 both at the center have been excluded. By PR 225 we have \(g=\gcd(v,a-1)=2\). Use
\[
 X/2=P^cQ^d,\qquad Y/2=r-1=2^uP^eQ^f,\qquad
 X+1=3^i5^j,\quad Y+1=2r-1=3^{2H}5^{2J}=W^2,
\]
\[
 Z=2^wr^\eta,\quad w=v/2,\quad \eta=(a-1)/2,\quad
 X/2=rZ^2-1 .
\]
Here P,Q are distinct odd left primes, neither 3 nor 5, \(r\equiv1\bmod4,\ r\equiv-1\bmod3,\ r\equiv3\bmod5,\ r\ge61\). The center residues at X and Y are 7 and 1 modulo8; hence i,j odd and the Y exponents even, as displayed. The center 5 divides \(Z\pm1\), so \(w-\eta\) even (the order of 2 modulo5 is four); coprimality gives w,η odd. w=1 is impossible because at any left prime L, \(Z\equiv2^w\bmod L\), so if \(Z=\pm1\bmod L\), w=1 would force every left prime equal to 3. Thus w≥3 and \(X/2\equiv7\bmod8\).

We first derive a special two-solution situation for the Pell-type equation \(15x^2-2P y^2=1\), then use a new elementary smooth-coordinate uniqueness lemma to contradict it.

## 1. The unchanged left prime and the odd exponent difference

By PR 227, a base factor \(Z-1\) or \(Z+1\) containing no external prime must have a supporting prime whose gap valuation exceeds its Y valuation and hence whose X/Y exponents agree. Neither 3 nor 5 can play this role, as the X center exponents are odd and Y even. Rename the unchanged left prime P, so c=e and the other left exponent grows, d>f (the X left odd part is larger than the Y left odd part). Write \(n=d-f>0\).

Since \(X/2=rZ^2-1\equiv r-1\bmod3,5\), cancelling the nonzero common factors modulo3,5 gives
\[
 Q^n\equiv2^u\bmod3,5 .
\]
If n even, the congruence modulo5 forces u even because 2 has negative quadratic character modulo5. Both left halves would then have identical squareclass, while their right counterparts are r and \(rZ^2\) with Z even. The minus-form descent of PR 220 contradicts this. Hence n is odd.

Both left odd parts are 3 modulo4, so \(Q^{d-f}=1\bmod4\) and n odd imply \(Q=1\bmod4\). The fact that \(Q\mid Z^2-1\) gives \(2^w=\pm1\bmod Q\), with w odd. A prime Q=5 modulo8 has 2-order divisible by four; thus Q cannot be 5 modulo8. Hence \(Q\equiv1\bmod8\). The residue 7 of the X left odd part forces \(P\equiv7\bmod8\) and c=e odd.

## 2. Split the two neighbors of W

From \(r=(W^2+1)/2\),
\[
 (W-1)(W+1)=2(r-1)=2^{u+1}P^e Q^f .
\]
The two even factors have gcd 2, and each must contain an odd prime. Indeed if \(W-1=2^k\), divisibility of \(W=2^k+1\) by 3 forces k odd, while divisibility by 5 forces k=2 modulo4, impossible. If \(W+1=2^k\), then \(W=2^k-1\) is supported on only 3 and 5 and \(4\mid k\). For any k>4 divisible by four the classical Bang–Zsigmondy primitive-divisor theorem supplies a prime of exact order k, distinct from 3 and 5, impossible. Hence k=4, W=15, r=113 and r−1=112 has only one odd prime, contradiction. Thus the split has one distinct odd prime in each neighbor.

Moreover P must be in W−1. If W+1=2P^e then W+1=14 modulo16 and W−1=12 modulo16, with valuation two at 2; but \(4Q^f=4\bmod16\), impossible. If instead W−1=2Q^f then W−1=2 modulo16 and W+1=4 modulo16; \(4P^e=12\bmod16\), impossible. These two alternatives exhaust the assignments with P in W+1. Therefore
\[
 W-1=2^\lambda P^e,\qquad W+1=2^\mu Q^f,\quad \{\lambda,\mu\}=\{1,u\}.
\]
In either assignment of λ,μ, u=2 or 3 is impossible: if λ=1 then W−1=14 modulo16 and W+1=0 modulo16 forces \(u\ge4\). If μ=1 then W+1=2 modulo16 and W−1=0 modulo16 gives the same. In particular u≥4.

If u even, \(Q^n=2^u\bmod5\) and n odd imply Q a quadratic residue modulo5. The relation \(W+1=2^\mu Q^f=1\bmod5\) then forces μ even, hence μ=u and λ=1.
If u odd, \(Q\) is a nonresidue modulo5, λ and μ are odd, and \(W+1=1\bmod5\) forces f odd.

We next show λ=1 even in the u odd case. Suppose λ=u, so W−1 is divisible by 16 and W=1 modulo8. As \(W=3^H5^J\), the independent residues 3 and 5 modulo8 imply H,J even. Thus W=A_0² with \(A_0\) supported exactly on 3,5. Now
\[
 (A_0-1)(A_0+1)=2^uP^e .
\]
Their gcd is 2, and one factor must be a pure power of 2. If \(A_0-1=2^k\), then 3|A_0 implies k odd and 5|A_0 implies k even, impossible. If \(A_0+1=2^k\), the same primitive-divisor argument for \(2^k-1\) supported only on 3,5 forces k=4 and \(A_0=15\). But that gives W=225 and \(r=(225^2+1)/2=25313=17\cdot1489\) composite. Contradiction.

Thus always
\[
 \boxed{W-1=2P^e,\quad W+1=2^u Q^f,\quad W\equiv7\bmod8,\quad H,J\text{ odd}.}
\]
In particular \(W=15A^2\), with A positive and supported on primes 3,5 (A=1 permitted).

Finally f is odd also when u even. Otherwise \(W+1=B^2\), \(B=2^{u/2}Q^{f/2}\), and \((B-1)(B+1)=W=3^H5^J\). The two odd factors are coprime and both exceed one, so each is a pure power of 3 or 5. If u≥6 then B=0 modulo8 and B−1=7 modulo8, impossible for such a power. If u=4 then B=4 modulo8, forcing \(B-1=3^H,\ B+1=5^J\). Their difference is two, with H,J odd. The elementary power lemma of PR 214 gives H=J=1: modulo7 the only odd-power residues with difference two force H,J=1 modulo6, and if H>1 the equation modulo9 would require J=5 modulo6. Thus B=4, contradicting \(Q^{f/2}>1\). This finishes f odd, and because n odd, d is even.

## 3. A smooth-coordinate uniqueness lemma (elementary proof)

**Lemma.** For any fixed odd prime \(P\notin\{3,5\}\), the equation
\[
 15x^2-2P y^2=1
 \tag{L}
\]
has at most one solution in positive integers x,y in which every prime divisor of x belongs to \(\{3,5\}\).

### 3.1. Parametrize from the least solution

Suppose positive solutions exist. Write \(\theta=x\sqrt{15}+y\sqrt{2P}>1\). The reciprocal is \(x\sqrt{15}-y\sqrt{2P}>0\). Let θ₀ be the least such number with positive integer coordinates \(x_0,y_0\) (exists by well-ordering in y, since x is strictly increasing with y for (L)).

The quotient of two such numbers is an ordinary integral norm-one unit in \(\mathbb Z[\sqrt{30P}]\):
\[
 \theta_2/\theta_1 =
 (15x_1x_2-2P y_1y_2)+(x_1y_2-x_2y_1)\sqrt{30P}.
\]
Let \(\epsilon>1\) be the fundamental positive integral unit of norm one for \(T^2-30PU^2=1\). Since θ₀² is an ordinary positive integral unit (\(15x_0^2+2P y_0^2+2x_0y_0\sqrt{30P}\)), we have θ₀²=ε^k for an integer k≥1. If k>2, then \(\theta_0/\epsilon>1\) has integer coordinates in \(\sqrt{15},\sqrt{2P}\), since multiplication by the inverse of an integral Pell unit preserves this form. Its reciprocal is the conjugate, so its coordinates are positive; this contradicts minimality. If k=2 then θ₀=ε, impossible since \(\theta_0+\theta_0^{-1}=2\sqrt{15}x_0\) is irrational and \(\epsilon+\epsilon^{-1}\) integral. Hence θ₀²=ε. For any positive solution, θ/θ₀ is a positive integral norm-one unit ≥1, so \(\theta=\theta_0^{2m+1}\) for some integer m≥0.

This applies the classical ordinary Pell-unit parametrization only in the squarefree field with discriminant part 30P. The generalized odd-power assertion itself has just been justified by minimality.

### 3.2. The quotient polynomial and its forbidden factors

Put \(T=15x_0^2\), so \(\theta_0=\sqrt T+\sqrt{T-1}\), \(\theta_0^{-1}=\sqrt T-\sqrt{T-1}\). For odd \(N\ge1\) define the integer polynomial
\[
 F_N(T)=\frac{(\sqrt T+\sqrt{T-1})^N+(\sqrt T-\sqrt{T-1})^N}{2\sqrt T}
       =\sum_{j=0}^{(N-1)/2}{N\choose 2j}T^{(N-2j-1)/2}(T-1)^j .
\]
This is the ratio \(x_N/x_0\) in the odd-power parametrization, so \(x_0 F_N(T)=x_N\). In particular if \(x_N\) uses only primes 3,5, so does the positive integer \(F_N(T)\).

For odd m,n the power identity gives the composition law
\[
 F_{mn}(T)=F_m(T)\,F_n(T F_m(T)^2).
\]
Indeed the new value of \(T\) for the odd-powered unit \(\theta_0^m\) is \(T F_m(T)^2\); its reciprocal has the matching conjugate. In particular if m divides N and m odd, then \(F_m(T)\mid F_N(T)\).

The low-degree ratios are
\[
 F_3(T)=4T-3=3(20x_0^2-1),\qquad
 F_5(T)=16T^2-20T+5=5(720x_0^4-60x_0^2+1).
\]
Each parenthesis exceeds one for \(x_0\ge1\) and is coprime to 15:
* \(20x_0^2-1\equiv-1\bmod5\); modulo3 it is \(2x_0^2-1\), nonzero for every integer x₀.
* \(720x_0^4-60x_0^2+1\equiv1\bmod15\).

Thus neither 3 nor 5 can divide an odd index N of a smooth coordinate: otherwise its corresponding ratio \(F_3\) or \(F_5\) divides \(F_N\) and contains a prime other than 3,5.

If neither divides N, the binomial expression gives \(F_N(T)\equiv(-1)^{(N-1)/2}N\bmod3,5\), because \(15\mid T\) and the constant term comes only from \(2j=N-1\). So \(F_N(T)\) is coprime to 15. In the smooth-coordinate situation it must equal one. But if N>1 the binomial expression is strictly greater than one: its last term alone is \(N(T-1)^{(N-1)/2}>1\), and every term is positive for \(T\ge15\).

Consequently N=1 and every smooth x occurs only at the least solution. This proves the lemma with no logarithmic-form bound, no classification of defective Lehmer terms, and no search over P.

## 4. Two distinct smooth solutions from the triple identities

Section 2 gives \(W=15A^2\) with A smooth, and \(W-1=2P^e\) with e odd. Put \(V=P^{(e-1)/2}\). Then
\[
 15A^2-2P V^2=1 .
\]
On the X side, \(X+1=3^i5^j=15S^2\) with i,j odd, so S is smooth. Also \(X/2=P^e Q^d\), e odd and d even. Put \(U=P^{(e-1)/2}Q^{d/2}\). Then
\[
 15S^2-2P U^2=1 .
\]
These two positive solutions of the same (L) are distinct: \(X+1>Y+1=W^2>W\) implies S>A (equivalently \(U>V\) since d>0). This contradicts Section 3.

**Theorem.** Under the prior rank-six odd-m right-singleton reduction b=1, **both 3 and 5 at the center with exactly one external prime is impossible** (indeed, the proof after Section 1 applies to any such match having an unchanged left exponent). Combining PRs 217, 220, 222–231 and this proof, the entire rank-six odd-m configuration with at most one distinct external prime in m is excluded, conditional on the preceding rank-six support reduction. Thus any rank-six odd-m match requires at least two distinct external primes. The remaining larger-external-count, even-m, and larger-support configurations are not excluded; this is not a solution of all of #850.

The proof of the new smooth-coordinate lemma is elementary. Its binomial constants, low-degree obstructions, composition-to-divisibility transfer and smooth-factor contradiction are checked separately in Lean; the full inherited structural reduction and ordinary Pell parametrization are written arguments. Independent human review and novelty assessment remain pending.
