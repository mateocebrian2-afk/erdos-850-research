# A prime-power obstruction with only two divisible coordinates (Erdős #850)

Analytic partial theorem, 21 December 2026.

Let x<y be positive integers satisfying rad(x+i)=rad(y+i) for i=0,1,2.
Suppose that x+i divides y+i and x+j divides y+j for distinct i,j in {0,1,2}.
Define the positive integer

    k = (y-x)/lcm(x+i,x+j).

**Theorem.** k has at least two distinct prime divisors.

The adjacent-coordinate case (j=i+1), in which the lcm is the product, is the new part. Neither divisibility at the remaining coordinate nor a bound on x,y,k is assumed. The nonadjacent case follows directly from known support restrictions. This is a partial result, not a resolution of the problem.

We prove the following slightly more general statement for the adjacent case.

**Lemma.** Let z be a positive integer with at least two distinct prime divisors, let e be +1 or -1 with z+e,z+2e positive, and let k be 1 or a prime power. Then

    Y = z + k(z+e)(z+2e)

cannot have rad(Y)=rad(z).

## 1. Reduction to an equation in an odd prime power

If rad(z)=rad(Y), every prime dividing z divides k(z+e)(z+2e), and hence divides 2k. Since z has at least two distinct prime divisors, k cannot be 1 or a power of 2. Thus k=p^a with p an odd prime, a>=1, and z=2^c p^d with c,d>=1, z>=6.

The two numbers z and z+2e are even and exactly one has 2-adic valuation 1. Since z+e and k are odd, the valuation of Y is the smaller of these distinct valuations, namely 1. Hence Y=2p^b by radical equality. Since (z+e)(z+2e)>=20, Y>2k, so b>a.

The valuation of k(z+e)(z+2e) at p equals a; if d differs from a, the valuation b of Y equals min(d,a), a contradiction. Thus d=a and z=2^c k. Set t=b-a>0 and P=p^t. The equality for Y becomes

    P = (z+e)(z+2e)/2 + 2^(c-1)
      = 2^(2c-1) k^2 + 3e 2^(c-1) k + 1 + 2^(c-1).    (1)

Reducing modulo p gives p|2^(c-1)+1, so c>=2. Then z>=4k, and (1) implies P>(4k-2)^2/2>k^2 for k>=3. Thus t>2a, and reduction modulo k gives

    k | 2^(c-1)+1, hence k <= 2^(c-1)+1.               (2)

Also

    P-1 = 2^(c-1) (2^c k^2 + 3e k + 1),

which is divisible by 2^c because k is odd. If t were odd, the elementary factorization of p^t-1 would give v2(p^t-1)=v2(p-1); so p>=2^c+1, contradicting (2) and p<=k. Thus t is even.

The standard 2-adic lifting-the-exponent identity gives

    v2(p^t-1) = v2(p^2-1) + v2(t) - 1.

Since one of p-1,p+1 has valuation 1, the largest power of 2 dividing the other is at most p+1. Therefore

    2^c <= 2^(v2(p^2-1)-1) * 2^v2(t) <= (p+1)t.       (3)

On the other hand, z>=12 and 2^(c-1)=z/(2k)<=z/6. Hence

    P <= z^2/2 + 5z/3 + 1 < z^2.

Since t is even, taking square roots yields

    p^(t/2-a) < 2^c <= (p+1)t.                        (4)

## 2. Uniform exclusion except for three small bases

For k>=5, (2) yields z>=2k(k-1). The bound z-2>=3k^2/2 holds because k^2/2-2k-2>=0 for k>=5. In (1),

    P > (z-2)^2/2 >= 9k^4/8 > k^4.

Consequently even t>=4a+2. The ratio p^(t/2-a)/t strictly increases as t increases by 2 for t>=2, since the ratio of successive values is pt/(t+2)>1. By (4) at the first possible t we obtain the necessary condition

    p^(a+1) < (p+1)(4a+2).                            (5)

The ratio p^(a+1)/((p+1)(4a+2)) increases in p>=3 (write p^(a+1)/(p+1)=p^a*p/(p+1)) and in integer a>=1 (the successive ratio is p(4a+2)/(4a+6)>1). Thus (5) fails throughout p>=7,a>=1 because 49>48; throughout p>=5,a>=2 because 125>60; and throughout p>=3,a>=3 because 81>56. With k>=5, only k=5 and k=9 remain. The case k=3 was not subject to the k>=5 bound.

## 3. Exact small cases

Use (2),(4), always with t even and t>2a.

- k=9: t>=10. For t>=12 monotonicity in t and 3^(12/2-2)=81>4*12 exclude all such t. At t=10 the bound is 27<2^c<=40, so c=5 and k does not divide 17.
- k=5: t>=6. For t>=8 monotonicity and 5^(8/2-1)=125>6*8 exclude all such t. At t=6 the bound is 25<2^c<=36, so c=5 and k does not divide 17.
- k=3: t>=4. For t>=10 monotonicity and 3^(10/2-1)=81>4*10 exclude all such t. At t=4, 3<2^c<=16 and 3|2^(c-1)+1 give c=2 or 4. At t=6, 9<2^c<=24 gives c=4. At t=8, 27<2^c<=32 gives c=5, but 3 does not divide 17. The possible values of P from (1) for c=2 are 57 and 93, and for c=4 are 1089 and 1233. None equals the required P=81 or 729.

All possibilities have been ruled out. This proves the lemma.

## 4. Application to the original three-coordinate problem

For the adjacent case, the two lower entries are coprime. Their product divides y-x. For the other lower entry z, write e=+1 when z=x and e=-1 when z=x+2. Its upper entry is exactly Y=z+k(z+e)(z+2e), with rad(Y)=rad(z). When z has at least two distinct prime factors, the lemma applies.

A known reduction of Chowdhury rules out any coordinate consisting of two powers of the same base. Alternatively, the following elementary argument, supplied by the adversarial reviewer, proves the remaining cases without invoking that reduction or Zsigmondy's theorem.

### Adjacent case when z is a prime power

We cannot have z=1, since rad(Y)=1 would force Y=1. As before rad(z)|2k.

If k=2^a for a>=0 (including k=1), we must have z=2^c. For c=1 only e=+1 is possible by positivity, and Y=2(1+6k) is not a power of 2. For c>=2, the difference Y-z has valuation a+1 at 2; since Y>2^(a+1) and Y is a power of 2, the valuation of z must equal a+1, so c=a+1. In particular a>=1. For a>=2,

    Y/z = 2[2^(a-1)(2^(a+1)+3e)+1]

has valuation 1 and exceeds 2, contradicting that it is a power of 2. For a=1 we get z=4, Y=16 if e=-1 or Y=64 if e=+1. These yield (x,y)=(2,14) or (4,64), both contradicting another radical equality (rad(2) differs from rad(14), or rad(5) differs from rad(65), respectively).

If k=p^a with p odd and z a power of 2, then c=1 is excluded by the same Y=2(1+6k) computation. For c>=2 the valuations of z and Y-z at 2 differ, so Y has valuation 1 and exceeds 2; it cannot be a power of 2.

The remaining possibility is k=p^a and z=p^d, p odd. Radical equality requires Y=p^b. Since Y>k and v_p(Y-z)=a, b>a and d=a, so z=k. Then

    Y/z=k^2+3e k+3

is a positive power of p and is divisible by p; therefore p=3. This expression is 3 modulo 9, so it must equal 3. Thus k=3 and e=-1, giving x=1, y=7, contrary to rad(x)=rad(y).

### Nonadjacent case

Since x=1 would force y=1, put m=x+1>=3 and g=gcd(x,x+2) in {1,2}. Then y-x=k(m^2-1)/g. Every prime of m divides y-x and is coprime to both g and m^2-1 (if g=2 then m odd). Consequently rad(m)|k. If k=1 this is impossible, and if k=p^a then m=p^d, y+1=p^b with d>=1. Since (m^2-1)/g>1, we have y+1>k, hence b>a. The difference y-x has valuation a at p, so d=a by the unequal-valuation rule. Thus m=k and

    (y+1)/m=1+(m^2-1)/g.

If m is odd, g=2 and the quotient (m^2+1)/2 exceeds 1 but is coprime to p, contradiction. If m even, g=1 and y+1=m^3. Equality of radicals of m-1 and m^3-1 implies that every prime of m^2+m+1 divides gcd(m-1,m^2+m+1)=gcd(m-1,3). Thus m^2+m+1 is a power of 3. If 3 divides this expression then m=1 modulo 3 and the expression is exactly 3 modulo 9, so it would equal 3. But it exceeds 3. Contradiction.

This proves the theorem in all cases by elementary valuation and congruence arguments.

## References, review, and limitations

- Thomas Bloom, Erdős problem #850, https://www.erdosproblems.com/850.
- Saajid Chowdhury, *Valuation Witnesses and an Exhaustive Search for Erdős's Problem 850*, https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex (Proposition on multiplicative independence; Proposition on two divisible larger coordinates, and subsequent remark). The no-prime-power-coordinate lemma and adjacent/nonadjacent multiplier support relations are prior reductions. Combined, they already give the nonadjacent conclusion. The elementary completion in section 4 avoids reliance on these reductions while acknowledging them. The new contribution is the uniform prime-power exclusion for adjacent multipliers, by the valuation, lifting-the-exponent and exponential inequalities in sections 1–3. The known reduction is included for clarity.
- A preprint dated 21 December 2026, *An explicit height threshold for the three-term Erdős–Woods problem (Erdős #850)*, https://hexagonmath.org/pdf/2612.05329v1, reports a height threshold using a stated fixed-parameter length comparison. It does not claim to settle the three-term question and does not enter our proof. We have not evaluated its stated comparison.
- A separate AI adversarial reviewer checked every valuation, inequality, monotonicity argument and small case, and supplied the elementary completion in section 4. We checked that completion independently. No unresolved objections from that review. The new result does not depend on the earlier coordinatewise-divisible results of this project. A literature and targeted web search found no matching uniform adjacent-prime-power obstruction, but absolute priority remains unconfirmed and external mathematical review is required.

Project directed by Mateo Cebrian Fraile; derivation and adversarial checking by ChatGPT (GPT-6.2) and an independent AI subagent. No human peer review is claimed. The obstruction does not cover k with two or more prime factors or pairs in which fewer than two coordinates divide. The original problem is open.

The companion exact Python script reproduces the six final candidate rows of section 3 and separately tests odd prime-power k<=100000, 2<=c<=60 satisfying (2) (9,684 k values; 166 (k,c) pairs; 332 signed tests; no hits). The finite experiment is illustrative, not the proof. A limit of the relaxed lemma: k=46, z=92, e=-1 gives Y=376832=2^14*23, and rad(z)=rad(Y)=46, with all three lower entries having at least two prime factors. This is not a triple solution (the radical condition at 91 fails: 376831=91*41*101). It shows that the remaining-coordinate radical condition alone cannot exclude every multiplier with two prime factors.
