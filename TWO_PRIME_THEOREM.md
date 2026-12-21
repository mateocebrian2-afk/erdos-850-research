# A uniform two-prime obstruction for Erdős problem 850

**Analytic partial theorem, 21 December 2026.** Follow-up to our finite multiplier exclusion (Erdős Problem a Day reference TGD4HR). No human peer review is claimed.

## Statement

Let rad(n) be the product of the distinct primes dividing a positive integer n, and let omega(n) be their number. Suppose positive integers x < y satisfy

  rad(x+i) = rad(y+i), and (x+i) divides (y+i), for i=0,1,2.

Define g=gcd(x,x+2) and M=(y−x)/lcm(x,x+1,x+2).

**Theorem.** Every such pair satisfies omega(g+2M) >= 3, with no bound on M.

The earlier work of Saajid Chowdhury establishes disjoint endpoint supports; in particular a single-prime endpoint parameter is impossible, and when g+2M has two distinct prime divisors, the endpoint quotients are powers of distinct primes (see the "endpoint identity" and "endpoint shape" sections of [paper.tex](https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex)). We show that this latter case is impossible as well, uniformly. No claim is made about solutions outside the coordinatewise-divisible branch.

## 1. Reduction

Write m=x+1, h=M/g, N=1+2h. Here x>=2 (rad(1)=1), so m>=3, g is either 1 or 2, M is a positive integer, and the endpoint quotients are

  c0=1+h m(m+1),   c2=1+h m(m−1).

They are integers, each congruent to 1 modulo M, since the products divided by g are integers. Each endpoint quotient exceeds N and every prime dividing it divides the corresponding coordinate m−1 or m+1. Multiplying the expressions by g and using m=±1 modulo such a prime shows that their prime supports lie in E=g+2M=gN. The endpoint quotients are coprime: their common prime could only be 2; when g=1 both endpoints are odd and their quotients odd, when g=2 and M even both quotients are odd, and when g=2 and M odd their difference Mm is odd.

Both quotients exceed 1, so E cannot have just one distinct prime factor. Assume E has exactly two. If g=2 and M is even, E=2(M+1) and M+1 is an odd prime power; c0 and c2 are odd and cannot share its only odd prime, contradiction. Otherwise N=E for g=1, or N=M+1 even for g=2 and M odd. In both cases N is a product

  N=P Q,   P<Q,

where P and Q are positive powers of distinct primes p and q. The endpoint quotients are powers of p and q, one each. Let epsilon be +1 or −1 so that the p-power quotient c_P belongs to coordinate m−epsilon and the q-power quotient c_Q to m+epsilon. Set v=m−epsilon, w=m+epsilon. By their formulas,

  2c_P=2PQ+(PQ−1)v(v+3 epsilon),         (1)
  2c_Q=2PQ+(PQ−1)w(w−3 epsilon).         (2)

In particular c_P,c_Q>N.

## 2. A common order and a gap

The integers P,Q are units modulo M because PQ=1+2M/g, and PQ=1 modulo M. (Here 2/g is an integer.) Let k=ord_M(P)=ord_M(Q), which exists since M>1. Indeed, P>=2, Q>P, and M is either (PQ−1)/2 or PQ−1, so P<M. Thus k is not 1. If g=2, P²−1<M, excluding k=2. If g=1, P²−1<2M since P<Q, so k=2 would force P²−1=M and hence PQ=2P²−1, impossible modulo P. Therefore k>=3.

The order of P divides the order of p modulo M, and similarly for Q and q. As c_P and c_Q are 1 modulo M, both are kth powers. Since c0>c2>1, the difference between kth powers is at least k c2^((k−1)/k). Consequently

  2h m = c0−c2 >= 3 c2^(2/3).

Using c2>h m(m−1), cubing gives 8h m>27(m−1)². Dividing by m and expanding (m−1)²/m=m−2+1/m gives

  m < 2+8h/27 = 2+4(PQ−1)/27.          (3)

If k>=4 the same argument with 4 c2^(3/4) instead gives

  h m > 16(m−1)^3.                     (4)

## 3. The only possible common order-three case

If k=3, j=(P³−1)/M is a positive integer. The inequality P³−1<P(PQ−1) follows from Q>P and P>=2.

* For g=1, 0<j<2P and j=2 modulo P, hence j=2 or j=P+2. The first would imply Q=P², which is impossible for powers of distinct primes. The second yields (P+2)Q=2P²+1, so P+2 divides 9. As P>=2, this forces P=7 and Q=11, M=38.
* For g=2, 0<j<P and j=1 modulo P, hence j=1, again forcing Q=P².

We next show that if q!=3 then Q divides w. Since q divides w, q does not divide w−3 epsilon. Also q does not divide PQ−1. Since c_Q>N>=Q and c_Q is a power of q, the q-valuation of 2c_Q is strictly greater than that of 2PQ. Equation (2) forces v_q(w)=v_q(2PQ)>=v_q(Q). Hence Q divides w. Likewise P divides v when p!=3.

In the exceptional case P=7,Q=11, formula (3) gives m<2+4*76/27<14. Since 11 divides m+epsilon, m+epsilon=11 (it is positive and less than 15); then m−epsilon equals 9 or 13, neither divisible by 7. This contradicts P|v. So k>=4 in every remaining case.

## 4. Contradictions for k>=4

As h=(PQ−1)/2<Q²/2, inequality (4) requires

  16(m−1)^3/m < Q²/2.                 (5)

If q!=3, then Q divides m+epsilon by the valuation argument, hence m>=Q−1. The larger prime power Q is at least 4 (Q=3 would be a power of 3). Thus m>=3, m−1>=Q−2>=Q/2 and (m−1)/m>=2/3. Consequently

  16(m−1)^3/m >= 16(Q/2)^2(2/3)=(8/3)Q²,

contradicting (5).

Now Q=3^u. By (2) and c_Q>N, the 3-valuation of w(w−3 epsilon) must equal u. Both factors are positive and divisible by 3 (m>=3); hence u=1 is impossible. If u=2, Q=9, then (5) fails since 16(m−1)^3/m>=128/3>81/2. Finally if u>=3, since the two factors differ by ±3, one must have valuation 1 and the other u−1. Thus either m+epsilon or m−2 epsilon is a positive multiple of Q/3, and

  m>=Q/3−2>=7, and m−1>=Q/3−3>=2Q/9.

It follows that

  16(m−1)^3/m
    =16(m−1)² (1−1/m)
    >=16(2Q/9)²(6/7)
    =384Q²/567 > Q²/2,

again contradicting (5). This finishes the proof for all Q. QED.

## 5. Scope and novelty

The theorem excludes an infinite family of parameter pairs without any computational cutoff. For example, g=1 and M=(5r−1)/2 for any odd prime r!=5 gives E=5r. It even excludes infinitely many pairs not rejected by the middle valuation obstruction alone: take primes r=569 modulo 686 (Dirichlet's theorem). Then r=569+686j, M−1=49(29+35j), and the factor 7 has valuation exactly 2 with unit part 1 modulo 7. These satisfy the earlier middle valuation witness and quadratic-residue necessary condition, yet are excluded by this theorem.

The proof is elementary and does not rely on the finite certificates from the first report or computational experiments. The earlier theorem that two endpoint primes imply two prime-power quotients is credited to Chowdhury. Our literature search found no uniform exclusion of this case, but priority and correctness await external review. The underlying Erdős problem remains open; in particular E with three or more distinct prime divisors and the non-coordinatewise-divisible cases remain.

**Attribution and review:** Mateo Cebrian Fraile initiated and directed this research. ChatGPT (GPT-6.2) derived the proof; a separate ChatGPT subagent adversarially checked both the non-3-power and 3-power cases, all small cases and arithmetic inequalities, and proposed the simplification in Sections 3–4. No unresolved objections from that review; no human mathematical verification is claimed.
