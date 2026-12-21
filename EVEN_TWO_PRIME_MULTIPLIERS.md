# Even two-prime multipliers in the two-divisibility branch of Erdős #850

Partial theorem, 21 December 2026.

Let x<y be positive integers satisfying rad(x+i)=rad(y+i) for i=0,1,2. Suppose two distinct coordinates i,j satisfy (x+i)|(y+i) and (x+j)|(y+j). Set

    k = (y-x)/lcm(x+i,x+j).

**Theorem.** For every odd prime p, neither k=2p nor k=2p^2 is possible.

More generally, if k=2p^a with a>=1, the following necessary conditions hold.

- Adjacent i,j: the remaining lower entry z must have the form 4p^d, with d>=1 and d not equal to a, 2a or 3a. If d>a, then p^(d-a)<=12p^a+1. If d<a, all three coordinates divide.
- Nonadjacent i,j: the middle lower entry m must have the form 2p^d with 1<=d<a; in particular all three coordinates divide. Moreover p=5 modulo 8, h=a-d is odd, and 3h<=2d+1.

In the fully divisible subcases above the full multiplier (y-x)/lcm(x,x+1,x+2) equals p^(a-d). These restrictions are independent of prior finite bounds. They are not exclusions for every a, for all two-prime multipliers, or for the full problem.

We write K=p^a. We use the known multiplicative-independence proposition of Chowdhury to infer that no lower coordinate is 1 or a power of one prime. Appendix A gives an elementary alternative in the present restricted setting. A standard valuation fact used repeatedly is that if two summands have distinct p-adic valuations, their sum has the smaller valuation. We also use the standard 2-adic LTE formula and the supplementary laws for the Legendre symbols (2/p) and (-1/p).

## 1. Adjacent case: valuation reduction

Let z denote the lower coordinate outside the adjacent divisible pair, and e=+1 if z=x, e=-1 if z=x+2. Then

    Y = z + 2K(z+e)(z+2e),   rad(z)=rad(Y).

Every prime of z divides 2K, so the no-prime-power-coordinate restriction gives

    z=2^c p^d, Y=2^b p^f, c,d,b,f>=1, z>=6.

The valuation of Y-z at p is a. If c=1, the valuation of Y-z at 2 is at least 3, hence b=1. Since Y>2K, we have f>a, which forces d=a. Putting z=2K gives

    Y/(2K) = 4K^2+6eK+3=p^(f-a).

Reducing modulo p forces p=3. But the expression is exactly 3 modulo 9 and exceeds 3, contradiction.

If c>=3, Y-z has valuation 2 at 2, hence b=2. Again Y>4K implies f>a and d=a. Write u=2^(c-2)>=2, z=4uK and t=f-a. Then

    P = p^t = 8u^2 K^2+6euK+u+1.                       (1)

Since z>=8K, P>(z-2)^2/2>K^2, so t>2a. By reduction modulo K, K|u+1 and u>=K-1. Thus z>=4K(K-1), z-2>=2K^2 for K>=3, and P>K^4. Also P<z^2: from P=(z+e)(z+2e)/2+u and u=z/(4K)<=z/12, we have P<=z^2/2+(19/12)z+1<z^2 for z>=24.

The valuation of P-1 at 2 equals v2(u), because P-1=u(8uK^2+6eK+1) with odd second factor. If t is odd, v2(p^t-1)=v2(p-1); thus p>=u+1 and p<=K<=u+1 imply p=K=u+1. So a=1, u=p-1, and P<16p^4. Since odd t>=5, p<16. As p-1 is a power of 2, p=3 or 5. The bound also rules out t>=7 since p^3>=27>16; t=5. For p=3,u=2 the two signed values of P are 255,327 rather than 243; for p=5,u=4 they are 3085,3325 rather than 3125.

If t is even, t>=4a+2. LTE gives

    u = 2^v2(p^t-1) <= (p+1)t.

This uses that one of p-1,p+1 has valuation 1 and the 2-part of the other is at most p+1. Taking square roots in P<z^2 gives

    p^(t/2-a) < 4u <= 4(p+1)t.                         (2)

The ratio p^(t/2-a)/t strictly increases over even t>=2 (successive ratio pt/(t+2)>1). At t=4a+2 the necessary inequality is therefore

    p^(a+1) < 4(p+1)(4a+2).                            (3)

The ratio of the two sides increases with p>=3 and a>=1: the p-dependent part is p^a*p/(p+1); the successive a ratio is p(4a+2)/(4a+6)>1. Inequality (3) fails for p>=29,a>=1 (indeed p>=25 suffices), for p>=7,a>=2, for p>=5,a>=3, and for p>=3,a>=5. It leaves precisely the following possible (p,a): p=3,a=1..4; p=5,a=1..2; p=7,11,13,17,19,23,a=1.

For each of those pairs, enumerate even t from 4a+2 up to the first failure of p^(t/2-a)<4(p+1)t. At each t enumerate powers of 2 u satisfying (2) and K|u+1. The entire list of remaining triples is displayed below, with the two signed values from (1). The integer checks can also be reproduced by the companion script. None equals the required p^t.

| p | a | t | u | e=-1 | e=+1 | Required |
|---:|---:|---:|---:|---:|---:|---:|
|3|1|6|8|4473|4761|729|
|3|1|8|8|4473|4761|6561|
|3|1|8|32|73185|74337|6561|
|3|1|10|32|73185|74337|59049|
|3|2|10|8|41049|41913|59049|
|11|1|6|32|989153|993377|1771561|
|13|1|6|64|5532865|5542849|4826809|

This rules out c>=3 for every a, leaving c=2.

## 2. Adjacent case: the critical 2-adic exponent

Now z=4p^d. The quotient Y/4 is a sum of two odd integers, so b>=3. Explicitly,

    Y/4 = p^d + K(8p^(2d)+6e p^d+1).                (4)

Since the parenthesis is 1 modulo p, the p-adic valuation f equals min(a,d) when a differs from d. It also equals a when d=a because the resulting unit equals 2 modulo odd p.

The adjacent divisible coordinates have quotients C1=1+2K(z+2e) at z+e and C2=1+2K(z+e) at z+2e. Radical equality requires their prime supports to be contained in

    gcd(z+e,2K+e),  gcd(z+2e,2K-e), respectively.     (5)

Both quotients are odd and greater than 1. If d=a, the first gcd is 1 (subtract twice 2K+e from 4K+e), contradiction.

When d=2a, z=4K^2. For e=+1, the first gcd divides 2 since 4K^2+1=2 modulo 2K+1; the gcd is odd, so it is 1. For e=-1, the second gcd is 1 since 4K^2-2=-1 modulo 2K+1. When d=3a, doubling z+e gives 8K^3+2e=e modulo 2K+e, so the first gcd is 1. These cases are all impossible.

If d<a, (4) shows f=d and b>=3, so z divides Y. All three coordinates therefore divide; as gcd(x,x+2)=2 in this case, their full multiplier equals 2k/z=p^(a-d).

Suppose now that d>a. Let w=p^d, q=p^(d-a)=w/K, and t=b-2. Equation (4) gives

    2^t = 8w^2+6ew+1+q,   0<q<=w/3.                (6)

An odd t is impossible: 2^t would be twice a square, but with e=-1 the right side is strictly between 2(2w-1)^2 and 2(2w)^2; with e=+1 it is strictly between 2(2w)^2 and 2(2w+1)^2. For even t write S=2^(t/2). Since w>=9, (6) is strictly between 4w^2 and 9w^2, giving 2w<S<3w. Also S^2=1 modulo q. The only roots of 1 modulo an odd prime power are +1,-1 (the two factors S-1,S+1 have gcd dividing 2). Thus

    S=jq+delta, delta=+1 or -1, 2K<=j<=3K.

Expanding (6), and dividing by q, gives

    (j^2-8K^2)q = 6eK+1-2delta*j.

The coefficient on the left cannot vanish since 8 is not a rational square; the absolute value of the right side is at most 12K+1. Hence

    p^(d-a)=q<=12p^a+1.                               (7)

This proves the claimed uniform restriction in the adjacent case.

## 3. Adjacent case: complete exclusion for a=1 and a=2

### a=1

The cases d=1,2,3 have already been ruled out. For p>=5, d>=4 violates (7) since p^3>12p+1. For p=3, d>=5 violates it; only p=3,d=4 remains. The two values of (6) are 52030 and 53002, neither a power of 2.

### a=2, d>a

We already excluded d=4,6. Inequality (7) excludes d>=7 for every p>=3 (p^3>12+1/p^2), and d=5 requires p<=11.

For d=3 and e=-1, (5) at C1 gives odd primes common to 4p^3-1 and 2p^2-1. Modulo any such prime, 2p=1, while 2(2p^2-1)=(2p)^2-2=-1, contradiction. For d=3 and e=+1, (5) at C2 gives odd primes common to 4p^3+2 and 2p^2-1, which must divide p+1; but 2p^2-1=1 modulo p+1. Thus d=3 is also excluded.

For d=5, exact values from (6) are as follows; none is a power of 2.

| p | e=-1 | e=+1 |
|---:|---:|---:|
|3|470962|473878|
|5|78106376|78143876|
|7|2259701494|2259903178|
|11|207498431834|207500364446|

### a=2, d<a

Here d=1, z=4p. If e=+1, the second support gcd in (5) requires odd primes common to 4p+2 and 2p^2-1; such a prime divides 2p+1, whereas 2(2p^2-1)=-1 modulo it. Thus e=-1.

Equation (4), after division by p, then yields

    P = Y/z = 8p^3-6p^2+p+1 = 2^t.

P>8, so reduction modulo 8 implies p=5 modulo 8. Also P=1 modulo p. Since (2/p)=-1 for p=5 modulo 8, t must be even. Let S=2^(t/2). From S^2=P<9p^3 and S^2=1 modulo p, put S=jp+delta, delta=+1 or -1, with 0<=j<3 sqrt(p)+1. Expansion gives

    p(j^2-8p+6)=1-2delta*j.

The odd right side is nonzero, so p<6 sqrt(p)+3. For p>=43 the opposite strict inequality holds (the difference increases in that range); with p=5 modulo 8 the only primes left are 5,13,29,37. The corresponding values of P are 856,16576,190096,397048; none is a power of 2. This completes the adjacent case for a=2.

## 4. Nonadjacent case

Let m=x+1, n=y+1, g=gcd(x,x+2). Since y-x=2K(m^2-1)/g, every prime of m divides 2K (g is coprime to m). The no-prime-power-coordinate restriction gives m=2^c p^d, hence g=1. Write n=2^b p^f. We have

    n = m + 2K(m^2-1).

If c>=2, the valuation of n at 2 is 1. Since n>2K, the p-adic valuation f exceeds a, forcing d=a. With u=2^(c-1)>=2 and t=f-a,

    p^t = n/(2K) = 4u^2 K^2+u-1.

In particular t>a, so K|u-1 and u>=K+1>=4. Modulo 4 the right side is -1, excluding even t. For odd t, v2(p^t+1)=v2(p+1); since u divides p^t+1, p>=u-1. Combined with p<=K<=u-1 this implies p=K=u-1. Then the right side is p(4p(p+1)^2+1), not a pure power of p. Thus c=1.

Now m=2p^d. If d=a, n=m^3. Radical equality at m-1 and n-1 implies that every prime of m^2+m+1 divides gcd(m-1,3), so this expression must be a power of 3, impossible: if divisible by 3 it is exactly 3 modulo 9, but exceeds 3.

If d>a, the valuation of n at p is a. Let t=b-1 and w=p^d. Then

    2^t = n/(2K) = 4w^2+p^(d-a)-1.

It is strictly between (2w)^2 and (2w+1)^2, so t is odd. Modulo 8 it forces p^(d-a)=5 modulo 8, hence p=5 modulo 8 and d-a odd (the exponent of every odd unit modulo 8 divides 2). But modulo p it gives 2^t=-1; taking Legendre symbols yields -1 on the left (odd t and (2/p)=-1) and +1 on the right ((-1/p)=1). Contradiction.

Thus d<a. In this case n/(2p^d)=1+p^(a-d)(m^2-1) is a power of 2, so m divides n. The full multiplier is k/m=p^(a-d). For this surviving configuration, set h=a-d, Q=p^h, w=p^d, and P=n/m=1+Q(4w^2-1)=2^t. Reduction modulo 8 implies Q=5 modulo 8, hence p=5 modulo 8 and h odd. Reduction modulo p gives P=1, so t is even as (2/p)=-1. Then S=2^(t/2) satisfies S^2=P and S=+1 or -1 modulo Q.

If h>=2d+1, then Q>=5w^2 and 1<S<2w sqrt(Q)<Q. Thus S=Q-1. Squaring would give Q=4w^2+1, impossible modulo p. Hence h<=2d-1, and Q divides w^2. Write S=JQ+delta, delta=+1 or -1. Expanding yields

    Q J^2+2delta J=4w^2-1.

Modulo Q this gives J=-delta/2 modulo Q, hence J>=(Q-1)/2 since J is nonnegative. On the other hand S<2w sqrt(Q), so J<2w/sqrt(Q)+1/Q. Consequently

    Q^(3/2)<4w+sqrt(Q)+2/sqrt(Q).

Dividing by w, the right side is at most 4+1/sqrt(5)+2/(5 sqrt(5))<5, since h<=2d-1 and p>=5, d,h>=1. If 3h>=2d+2, the left side divided by w is at least p>=5, contradiction. Thus 3h<=2d+1. This is an additional uniform restriction on the nonadjacent branch.

When a=1 the configuration is impossible because d>=1. When a=2 we have d=1 and the middle quotient equals

    P=4p^3-p+1=2^t.

Modulo 8 it implies p=5 modulo 8 (P>8), and modulo p it is 1, so t is even by the Legendre symbol as above. Write S=2^(t/2)=jp+delta, delta=+1 or -1, 0<=j<2 sqrt(p)+1 (since S^2<4p^3). Then

    p(j^2-4p)=-1-2delta*j.

The right side is odd and nonzero, so p<4 sqrt(p)+3. This fails for p>=23; the only primes with p=5 modulo 8 below 23 are 5,13. They give P=496,8776, not powers of 2. The theorem is proved.

## Appendix A: elementary treatment of the single-prime lower entries

This appendix, based on a suggestion by the adversarial reviewer, avoids using the previous multiplicative-independence reduction.

In the adjacent case rad(z)|2K, so if z is a power of one prime it is 2^c or p^d; z=1 is impossible. If z=2^c, then c=1 (only e=+1 possible) yields v2(Y)=1, and c>=3 yields v2(Y)=2. Neither can give a larger power of 2. For c=2,z=4, e=-1 would give x=2,y=2+12K and violate radical equality there. If e=+1, coordinate z+2=6 has quotient 1+10K, which must be an power of 3, i.e. 3^r for some positive integer r. It is 3 modulo 4, forcing r odd, but 1 modulo 5, forcing r divisible by 4, contradiction.

If z=p^d, then v_p(Y-z)=a and Y>K, so Y=p^f with f>a and d=a. Then Y/K=2K^2+6eK+5 is a positive power of p. This forces p=5. For a>=2 the expression is exactly 5 modulo 25 and exceeds 5, impossible. For a=1 it is 85 if e=+1, or 25 if e=-1. The latter would give z=5,Y=125 and (x,y)=(3,123), which fails radical equality at x. This disposes of the adjacent single-prime cases.

In the nonadjacent case rad(m)|2K. If m=2^c, c=1 is excluded by x=1, and c>=2 gives v2(n)=1, impossible for a larger power of 2. If m=p^d is odd, g=2 and n=m+K(m^2-1). As before n>K and v_p(n-m)=a force d=a, hence n=m^3; radical equality at m-1 is impossible by the argument in Section 4. This verifies the reduction needed for all cases of the theorem.

## References and scope

- Thomas Bloom, Erdős problem #850, https://www.erdosproblems.com/850.
- Saajid Chowdhury, *Valuation Witnesses and an Exhaustive Search for Erdős's Problem 850*, https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex. The multiplicative-independence proposition and two-divisibility support reductions are prior work; we do not claim them as novel. Our prior TWO_DIVISIBILITY_THEOREM.md excludes prime-power k; the present theorem has two distinct primes in k.
- The distinct uniform restrictions and the complete 2p, 2p^2 exclusions above were not found in the prior write-up or targeted literature search. Absolute priority and external mathematical validity remain to be checked.
- The companion script independently enumerates the fourteen signed candidates of Section 1 and reproduces all final checks. This is a finite exact check within a uniform proof, not an extrapolation from numerical evidence.
- A separate GPT-6.2 ChatGPT adversarial subagent checked the valuations, parity, inequalities, modular roots, all finite cases, and the extension from 2p to 2p^a and 2p^2, and supplied the elementary single-prime alternative in Appendix A (with its p=5 exception corrected and checked), as well as the stronger nonadjacent bound on h=a-d. No unresolved objections from that review. The project is directed by Mateo Cebrian Fraile; derivation and checking performed by AI; no human mathematical review or external acceptance claimed.
- The remaining case k=2p^a, a>=3, is not settled by these methods. For the genuine two-divisibility adjacent branch the missing lower coordinate has d>a subject to (7), while nonadjacent cases necessarily have all three coordinates divisible. Odd two-prime multipliers and arbitrary nondivisible triples also remain open.
