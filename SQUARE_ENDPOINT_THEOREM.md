# A simultaneous-square obstruction for Erdős problem 850

**Update (21 December 2026):** superseded by [PELL_SQUARECLASS_THEOREM.md](PELL_SQUARECLASS_THEOREM.md). The stronger theorem shows that two rational-square endpoint quotients are impossible, even without any coordinatewise divisibility assumption. The conditional bounds below are retained for the historical record and are now vacuous under the full #850 hypotheses.

Analytic partial theorem, 21 December 2026. A distinct follow-up to the finite multiplier result (submission TGD4HR) and the uniform endpoint two-prime obstruction (submission 2YUMTT).

## Statement

Let x<y be positive integers satisfying rad(x+i)=rad(y+i) and (x+i)|(y+i) for i=0,1,2. Define

- g=gcd(x,x+2), M=(y−x)/lcm(x,x+1,x+2).
- m=x+1, h=M/g, N=1+2h.
- c0=y/x, c2=(y+2)/(x+2).

Write omega(n) for the number of distinct prime factors of n. If both c0,c2 are perfect squares, then

**Theorem.** omega(M)>=3 and rad(c0 c2)<N/8.

In particular, when N is squarefree with exactly three distinct prime factors including 3, at least one endpoint quotient must be nonsquare. This does not exclude the whole three-prime endpoint case.

## 1. Square-gap identity

The endpoint formulas and support properties are the same as in TWO_PRIME_THEOREM.md:

  c0=1+h m(m+1), c2=1+h m(m−1),

with m>=3, g in {1,2}; m is even if g=1 and odd if g=2. All prime factors of the two quotients lie in the corresponding lower coordinates m−1,m+1, and the quotients are coprime. These facts follow directly from the radical equality and coordinatewise divisibility; see the earlier proof and Saajid Chowdhury's endpoint reduction.

Assume c0=A², c2=B². Then A>B>1 and gcd(A,B)=1. Let d=A−B and s=A+B. Since ds=2hm and A²+B²=2+2hm²,

  4h m²(h−d²)=d²(4−d²).                (1)

If d=1, (1) would require h>1 and therefore h>=3/2 (h is a positive half-integer), but its left side is then at least 27, not 3. If d=2, (1) forces h=4; then A=2m+1 and B=2m−1. Every prime of A divides m−1 and therefore 3, and every prime of B divides m+1 and therefore 3. This contradicts coprimality since A,B>1.

Hence d>=3; (1) implies d²>h. Also

  d=2hm/(A+B) < sqrt(h m/(m−1)),

because A+B>2B>2 sqrt(h m(m−1)). Thus d²<3h/2, in particular h>6. Set Delta=d²−h, so 0<Delta<h/2.

Rearranging (1) gives

  m² = f(Delta) = (h+Delta)(h+Delta−4)/(4h Delta)
               = (h−4)/(4 Delta) + 1/2−1/h + Delta/(4h).

For 0<Delta<h/2 and h>6, f is strictly decreasing: its derivative is 1/(4h)−(h−4)/(4 Delta²)<0, since Delta²<h²/4<h(h−4). If h is integral, Delta>=1, so

  m²<=f(1)=h/4−1/2−3/(4h)<h/4.       (2)

If h is nonintegral, necessarily g=2 and M is odd, Delta>=1/2, so

  m²<=f(1/2)=h/2−3/2−7/(8h)<h/2.     (3)

## 2. Bound on endpoint radical

By coprimality and the endpoint support conditions, rad(c0 c2) divides lcm(m−1,m+1)=(m²−1)/g. In the integral case (2) gives rad(c0 c2)< h/(4g) <= h/4 < N/8. In the nonintegral case g=2, (3) gives rad(c0 c2)<h/4<N/8. This proves the claimed radical bound.

Both endpoint prime supports lie in N: the usual reduction gives gN, and the only possible extra prime is 2 when g=2 and M is even, in which case both quotients are odd. If N is squarefree with three distinct primes, both nontrivial coprime square quotients must use at least two of these primes. They cannot use all three by the radical bound, so they omit exactly one prime, which must exceed 8. In particular if 3 divides squarefree N, it cannot occur in either square quotient: for an endpoint v divisible by 3, the expansion 2c=2N+(N−1)v(v±3) shows v3(2c)=1 because 9 divides v(v±3) but v3(2N)=1. Hence if squarefree N has exactly three primes including 3, the omitted prime would be 3, contradiction.

## 3. Odd multipliers with at most two prime factors

We have c0,c2=1 modulo M. Thus A,B are square roots of 1 modulo each full odd prime-power component of M, and modulo such a component the only roots are +1 and −1.

If M is odd, partition its full prime-power components into D (components dividing d) and S (components dividing s), depending on whether the roots have the same or opposite sign. Each component belongs to exactly one group, since gcd(d,s) divides 2. Set D,S to their products, with empty product 1, so DS=M.

Both groups are nonempty: d<M from d²<3h/2 and h>6. And s=2hm/d<2m sqrt(h); from (2) this is <h<=M in the integral case, and from (3) it is <sqrt(2)h<M in the nonintegral case. Thus neither d nor s can be divisible by all of M.

Suppose omega(M)<=2. Then S is a single odd prime-power component. As the roots have opposite signs modulo S, d=+2 or −2 modulo S, so S<=d+2 (d>=3), and D divides d.

If g=1, m is even; A,B odd and d even, d>=4. Since D is odd, D<=d/2. Hence M=DS<=d(d+2)/2. But d²<h*m/(m−1)<=4M/3, hence M>3d²/4, which is incompatible with M<=d(d+2)/2 for d>=4.

If g=2, M odd implies A,B have opposite parity (the difference c0−c2=Mm is odd), so d odd. Here M<=d(d+2), whereas d²<3M/4 gives M>4d²/3. These inequalities are incompatible for d>=6. For d=3 or 5, M<=35, and (3) gives m²<M/4<=35/4<9, impossible. This excludes every odd M with omega(M)<=2.

## 4. Even multipliers with at most two prime factors

Suppose M=2^a P with a>=1 and P either 1 or an odd prime power; this includes all even M with omega(M)<=2. Then A,B odd and d=2t with integer t>=2.

Both c_i−1 are divisible by M*m, because (m±1)/g is an integer. The roots of 1 modulo P (if P>1) are ±1, so t is 0 or ±1 modulo P; since t>=2, P<=t+1. For a power 2^b with b>=2 every square root of 1 is ±1 modulo 2^(b−1); this follows since one of the consecutive even factors A−1,A+1 has valuation exactly 1 and their product is divisible by 2^b.

If g=1 then m even. Set L=2^(a+v2(m)−2)>=1. From A²,B²=1 modulo 2^(a+v2(m)), t is 0 or ±1 modulo L. Thus L<=t+1, and 2^a<=2L. Consequently M<=2(t+1)^2. But d²<4M/3 gives M>3t², impossible for t>=5. For t<=4, (2) gives m²<M/4<=50/4<16, contradicting m even and >=4.

If g=2 then m odd. The case a=1 is impossible: one of (m+1)/2,(m−1)/2 is odd, so if M=2 modulo 4 the corresponding quotient is 3 modulo 4, not a square. Thus a>=2. Set L=2^(a−2)>=1; by the same root argument t is 0 or ±1 modulo L, so L<=t+1 and M<=4(t+1)^2. But d²<3M/4 gives M>16t²/3, impossible for t>=7. For t<=6, (2) yields m²<M/8<=196/8=24.5. As m is odd and >=3 this forces m=3; the endpoint coordinates 2 and 4 have only the prime 2, making nontrivial coprime endpoint quotients impossible.

This excludes every even M with omega(M)<=2, completing the proof.

## 5. Consequence for endpoint patterns and limitations

If M has at most two distinct prime factors, any proposed singleton endpoint supports {p},{q} with even orders of p and q modulo M are impossible, since each prime-power quotient is 1 modulo M and therefore has even exponent. More generally the theorem can rule out support patterns whose multiplicative relations modulo M force both endpoint quotients to be squares. This is a practical analytic filter even when E=g+2M has three or more distinct prime factors. It does not force both quotients to be squares for arbitrary support patterns.

This theorem is independent of the finite certificates and of the previous uniform two-prime result. Chowdhury's prior write-up provides the underlying coordinatewise reduction and endpoint identities, see https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex. The simultaneous-square differential identity, radical bound, and restriction on omega(M) were not located in the work consulted; absolute priority and external correctness remain to be checked.

Attribution: Mateo Cebrian Fraile directed the project; ChatGPT (GPT-6.2) derived the proof. A separate GPT-6.2 ChatGPT subagent checked the square-gap identity, radical inequality, odd and even cases, and small exceptions, independently deriving the stronger odd-multiplier restriction. No unresolved objections from the AI review; no human mathematical review claimed. The general Erdős problem is open.
