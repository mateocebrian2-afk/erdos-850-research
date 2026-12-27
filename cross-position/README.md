# Erdős #850 | Large falls and the excess after removing one prime

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments, generated the polynomial certificates and ran the checks. The original submission received [VERIFIED from Erdős Problem a Day](https://erdosproblemaday.com/submission/nhh6cb). The reviewers checked Part A3 using the two supplied verifiers. Neither part proves nonexistence.

Take $M>N\ge3$, $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume matching prime supports term by term. Write $r=\nu_p(X_i)$ and $s=\nu_p(Y_i)$ at each occurrence and put
$$
 F_i=\frac{Y_i}{\gcd(Y_i,X_i^2)},\qquad E_i=\frac{X_i}{\gcd(X_i,Y_i^3)}.
$$
Their local exponents are $(s-2r)_+$ and $(r-3s)_+$. In both parts $i,j,k$ can be any permutation of the positions.

**Part A.** For $M\ge2^{64}$,
$$
 \boxed{F_i^3 E_j E_k > M^{3/100}.}
$$
This allows unrestricted rises and falls. If $F_i\le M^{1/100}$, even when all three positions have a rise beyond twice the lower exponent, a prime at a different position has $r>3s$. If $F_i=1$ the largest outside ratio $r/s$ exceeds $841/275$.

**Part B.** The [companion proof](PAIR.md) gives an explicit bound for $M$ in terms of **any two** factors $Z=F_iF_j$, without controlling falls anywhere. In particular $Z>315$ for $M\ge2^{64}$ and $Z>(\log M)^A$ for all sufficiently large $M$ for every fixed $A>0$. This persists after discarding all contributions of any one prime chosen separately for each match. The original Part B does not use Part A or a finite exclusion. A [subsequent computer-assisted proof](../quadratic-gap/README.md) improves $315$ to $2^{24}$ for the same range.

## A1. Growth of the centers

Set $\delta=1/100$, $q=\log_M N$ and suppose $F_i(E_j E_k)^{1/3}\le M^\delta$. Necessarily $q>0.490$. Indeed if $q\le0.490$, then with $\epsilon=2^{-30}$,
$$
 F_i\ge\frac{M-1}{(N+1)^2}\ge\frac{1-\epsilon}{(1+\epsilon)^2} M^{1-2(0.490)}> M^\delta,
$$
using $(1-\epsilon)/(1+\epsilon)^2>3/4$, $M^{0.490}>2^{30}$ and $64(0.020-\delta)>1/2$. Thus $N>2^{30}$.

Each $g_h=\gcd(X_h,Y_h)$ divides $M-N$. The middle gcd is coprime to both others, whose gcd is at most 2. Hence
$$
 2M>\prod_h g_h\ge(Y_i/F_i)^{1/2}(X_j X_k/(E_j E_k))^{1/3}
 >2^{-1/128} M^{1/2+2q/3-\delta}.
$$
The local lower bounds follow by taking valuations. We used $\sqrt{F_i}(E_j E_k)^{1/3}\le M^\delta$ and $(1-\epsilon)^{256}>1/2$. Consequently
$$
 q<\tfrac32(1/2+\delta+(1+1/128)/64)<0.789.
$$

## A2. Polynomial certificates

The data in [intervals.json](intervals.json) consist of seven rows of the form $[\ell,h,[z,n,n,p,f,g]]$. Polynomials are lists of integer triples $[a,b,c]$ for $cX^aY^b$. The interval for $1000q$ is $[\ell,h]$. Take $z=-i$ for $i=0,-1$. For $i=1$ use $z=1$ and evaluate at $(-N,-M)$, which exchanges the endpoints without changing absolute values or valuations.

| Selected point $z$ | Intervals for $1000q$ | Values of $n$ | Separating primes $p$ |
|---|---|---|---|
| 0 | 490–695, 695–789 | 22, 20 | 17, 13 |
| 1 | 490–681, 681–736, 736–748, 748–764, 764–789 | 12, 12, 18, 16, 18 | 7, 23, 23, 23, 41 |

At least one polynomial of the pair has nonzero value by A3. Let $f$ denote such a polynomial and put $v=n/2$. At $(z,z)$ each translated monomial of bidegree $(a,b)$ satisfies $a+2b\ge n$. Thus $ar+bs\ge v\min(2r,s)$. At both other diagonal points $(w,w)$ for $w\in\{-1,0,1\}\setminus\{z\}$ each satisfies $6a+2b\ge n$, so $ar+bs\ge(v/3)\min(r,3s)$. The same lower bounds hold for the valuation of the sum.

Only 2 can be counted twice. Discard its contribution at the endpoint with $s=1$, losing at most $v$ bits. Translation costs less than one additional bit since $(1-\epsilon)^{256}>1/2$ and $v(1+2/3)<128$. Multiplication of the valuation bounds gives
$$
 |f|\ge 2^{-\lceil v\rceil-1}
 \left(\frac{M N^{2/3}}{F_i(E_j E_k)^{1/3}}\right)^v
 \ge 2^{-\lceil v\rceil-1} M^{v(1+2q/3-\delta)}.
$$

For each original term $cX^aY^b$ put $d_{ab}(q)=v(1+2q/3-\delta)-a q-b$. The checks at both ends $q_0$ of each interval, for both polynomials, establish $d_{ab}(q_0)>0$ for every term and
$$
 2^{\lceil v\rceil+1}\sum_{a,b}|c|\,2^{-\lfloor64d_{ab}(q_0)\rfloor}<1.
$$
After removing the floors this sum can only decrease. The unfloored expression is convex in $q$, hence is below 1 throughout the interval. Positivity of each $d_{ab}$ extends by linearity. Replacing $2^{64}$ by $M$ in the unfloored bound can only decrease the terms. The triangle inequality contradicts the preceding lower bound for $|f|$.

For the special case $F_i=1$, put $K=\max r/s$ over the two other positions. We have $K>3$, and $E_jE_k\le (g_jg_k)^{K-3}$ prime by prime. Also $g_jg_k\le 2(M-N)/\sqrt{Y_i}<2\sqrt M\le M^{33/64}$. Thus $K>3+(3/100)(64/33)=841/275$.

## A3. Why simultaneous vanishing is impossible

Remove any common factors among $X-z,Y-z$ for the three points, $X-Y$, $X^3-Y$, and $X^4-2XY+Y^2$. They are nonzero at the evaluation. The last is $(Y-X)^2+X^2(X^2-1)>0$. If $M=N^3$, the factors $N^2+N+1$ and $N^2-N+1$ could each have only prime 3 by reduction at the corresponding lower endpoint. This would require 3 at both endpoints. Removing these factors is only for checking nonvanishing. All bounds use the original polynomials.

Modulo the recorded prime $p$, the support assumption forces either both arguments outside $\{-1,0,1\}$ or both at the same $z$. In the first case a full grid check excludes common zeros of the reduced pair. In the second case the two shifted arguments have finite positive valuations $b_0,c_0$. For each polynomial take terms minimizing $i+(c_0/b_0)j$. Dividing by the common minimal prime power shows that simultaneous zeros require both initial forms to vanish on the same pair of nonzero residues.

The standard-library verifier checks each lower hull vertex coefficient is nonzero modulo $p$. Thus only a shared lower edge slope remains possible. If $c_0/b_0=A/B$ in lowest terms, exponents on the edge differ by multiples of $(A,-B)$. Removing a monomial gives a univariate polynomial in the same unit $U^A/V^B$ on both edges. Each nonzero residue is tested. The second program instead enumerates positive tie slopes and the intervals between them and tests initial forms in two units directly.

## Reproduction and limits

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python check.py
python independent.py
python check_pair.py
~~~

[check.py](check.py) uses the standard library. [independent.py](independent.py) uses SymPy. Both check the same data with different implementations. Their logs are [here](check.log) and [here](independent.log). The 28 endpoint bounds have maximum below 0.989. The certificates were found by solving linear translation constraints in weighted degree order. Reproduction requires only the recorded coefficients. [check_pair.py](check_pair.py) runs finite consistency checks for the pair identities in Part B, with [log](check_pair.log).

The certificates build on the translated-polynomial method in [THREE_RISES.md](../THREE_RISES.md). No earlier height search is required. All computations are internal checks. In particular these results still allow all three $F_i$ to be large and simultaneous large decreases.
