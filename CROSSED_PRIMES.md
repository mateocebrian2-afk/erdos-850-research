# Crossed endpoint congruences and a two-prime exclusion

26 December 2026 · Erdős #850 · Proposed computer-assisted partial result

Use $M=y+1>N=x+1\ge 2^{27}$ with equal prime supports at corresponding positions. Assume
$$
N+i\mid (M+i)^3\quad(i=-1,0,1),\qquad M\mid N^3.
$$
Write
$$
U=\frac{(M-1)^3}{N-1},\qquad V=\frac{(M+1)^3}{N+1},\qquad
Q=\frac{M^3}{N^5},\qquad R=\operatorname{rad}_{\rm odd}(UV).
$$
Use $D=d^2h$ from [ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md). In particular $D$ is a positive integer,
$$
D=\frac{4((M-N)^3-N^3(N^2-1))^2}{NM^3(N^2-1)^2},
\qquad R\mid D-4,\qquad 4<D<4\max(Q,Q^{-1}).
$$

## 1. Scope and conclusions

* For any number of primes, the crossed congruences below recover $N,M,D$ as least nonnegative residues from the two **unreduced** integers $U,V$. For odd primes in either quotient we recover the full corresponding upper valuation by an exact formula.
* If the **reduced fraction** $U/V$ has exactly two distinct primes in its numerator and denominator together, the proposed sieve gives
$$
\boxed{R>2^{34}=17\,179\,869\,184,\qquad D>2^{34}+4.}
$$
In this case $Q<2^{-32}$ or $Q>2^{32}$. On the low side $N>2^{91}$, and on the high side $N>2^{71.5}$. If both primes are odd, the respective bounds improve to $2^{93.5}$ and $2^{76}$.
* The finite exclusion uses only the basic crossed congruences, in combination with the height, coprimality and logarithmic estimates. The full reconstruction gives additional tests beyond the search range.

Two exceptionally large rises can coexist with extra primes in $U/V$. The two-prime exclusion does not address all such configurations. The hypotheses here are a subcase of the full problem. The earlier smaller-start exclusion was not rerun.

## 2. A local identity

Define
$$
P(z)=z^4-10z^3+64z^2-384z+1024,\qquad
\Psi(u,v)=\frac{(P(v)-uv^4/4)^2}{v^5(8-v)}.
$$
All congruences with rational numbers use cancellation before reduction. At the minus endpoint set $r=\nu_p(N-1)$, $s=\nu_p(M-1)$, $k=\nu_p(U)=3s-r$. Suppose $k>0$. Then $r,s\ge1$. For odd $p$,
$$
\boxed{\nu_p(D-\Psi(U,V))=s+\mathbf 1_{p=3}.} \tag{1}
$$
At a strict rise $s>r$ we may replace $\Psi(U,V)$ by $\Psi(0,V)$. In that case also $\nu_p(V-4)=r$. For $p=2$ and $k\ge3$ we obtain the lower bound $\nu_2(D-\Psi(U,V))\ge s$.

To prove this, put $x=M-1$, $A=N-1$. Keep $u=U,v=V$ fixed and define
$$
n(X)=\frac{(2+X)^3}{v}-1,\quad a(X)=n(X)-1,\quad
T(X)=u-3X^2+3Xa(X)-a(X)^2,
$$
$$
F(X)=\frac{(2n(X)^3-2T(X)/(n(X)+1))^2}{n(X)(1+X)^3}.
$$
At $X=x$ we have $n=N$, $T=(x-A)^3/A$, hence $F(x)=D$. At zero we have $n(0)=8/v-1$ and $F(0)=\Psi(u,v)$.

For an odd prime dividing $U$ we have $V\equiv4\pmod p$, since $M,N\equiv1\pmod p$. All local denominators are units near $X=0$, so the Taylor coefficients are $p$-integral. Modulo $p$ the linear coefficient is 48, by setting $(u,v)=(0,4)$. More explicitly, at $v=4$ the linear coefficient is $-3(u-2)(3u+8)$. Both the linear and quadratic coefficients are multiples of 3 in the ring localized at $p=3$, since $(2+X)^3$, $(1+X)^3$ and $T(X)$ have linear and quadratic coefficients divisible by 3. After dividing the linear coefficient by 3, its reduction at $(0,4)$ is $16$ modulo 3. Thus the linear term has valuation $s$ for $p\ge5$ and $s+1$ for 3. All higher terms have strictly greater valuation, proving (1).

At a rise $k=3s-r\ge2s+1$, so deleting $u$ from $\Psi$ does not change (1). Also
$$
V-4=\frac{12x+6x^2+x^3-4A}{N+1}.
$$
For odd $p$ and $s>r$ only the last term in the numerator has valuation $r$.

**The prime 2.** When $k\ge3$, $s\ge2$, $\nu_2(M+1)=1$ and $j=\nu_2(N+1)\le3$. Then $\nu_2(v)=3-j$, $\nu_2(n(0)+1)=j$ and $\nu_2(N-n(0))\ge s+j-1$. Both $A,a(0)$ are even. Thus $T(x)-T(0)$ has valuation at least $s+1$. The quantity $2T(0)/(n(0)+1)$ is integral at 2 since $4\mid T(0)$. Subtracting $2T(0)/(n(0)+1)$ from $2T(x)/(N+1)$ gives valuation at least $\min(s+2-j,s-1)=s-1$. The two expressions being squared in $F$ are therefore integral and congruent modulo $2^{s-1}$. Their squares agree modulo $2^s$ as $s\ge2$. The odd denominators agree modulo $2^s$ too.

For the plus endpoint apply the same proof at $(-N,-M)$, which exchanges $U,V$ and preserves $D$. The proof only requires local congruences there.

## 3. Simultaneous reconstruction

For each odd prime with exponent $k>0$ in $U$ take the modulus $p^{\lfloor k/3\rfloor+1}$. Take the same power of 2 only if $k\ge3$. Let $m_U$ be the product, and define $m_V$ similarly. These moduli are coprime. Odd supports are disjoint, and the smaller 2-adic order of the quotients is at most two. Each power used divides its corresponding upper endpoint since $3s=k+r$ with $r\ge1$. Section 2 gives the three simultaneous congruences
$$
\begin{aligned}
(N,M,D)&\equiv(8/V-1,\,1,\,\Psi(U,V))\pmod {m_U},\\
(N,M,D)&\equiv(1-8/U,\,-1,\,\Psi(V,U))\pmod {m_V}.
\end{aligned}
$$
In the dyadic case the bound on $N-n(0)$ just proved justifies the first coordinate as well.

At most two powers of 2 per quotient are omitted. Hence
$$
m_U m_V\ge (UV/16)^{1/3}>\frac{M^2}{4N^{2/3}}.
$$
With $t=\log_N M$, the [central](CENTER_DESCENT.md) and [endpoint bounds](ENDPOINT_WEIGHTS.md) give $11/9<t<29/15$. Thus $2t-2/3-|3t-5|>4/9$, so $m_U m_V>D$ by the bound in the introduction. Also $m_Um_V>M>N$. The least representatives are consequently the original three integers. The [Python implementation](check_crossed_identity.py) includes the function `reconstruct(U,V)`. Outputs for arbitrary inputs still need to satisfy the original equations and matching conditions.

### 3.1. Two exceptional primes that both grow

Suppose now that $t\to5/3$ and there is one prime per endpoint with $s>Lr$, for fixed $L\ge1$, with the two exceptional primes tending to infinity. Other primes in the quotients are allowed. On the minus side write $U=p^{3s-r}U_0$. By the local inequality of [ENDPOINT_WEIGHTS.md, §2](ENDPOINT_WEIGHTS.md) at the remaining primes,
$
U_0\le C_{-1}^{(3L-1)/2}\le [2(D-4)]^{3L-1}=N^{o(1)}.
$
Here $D=N^{o(1)}$, $U=N^{4+o(1)}$ and $p^r\le 2(D-4)$ since $p^{2r}\mid C_{-1}$. Hence $p^s=N^{4/3+o(1)}$. Similarly at the plus side write $q^w$ for the exceptional upper prime power. Both powers eventually exceed $N$ and $D$. Write $\langle x\rangle_m$ for the least nonnegative representative of a rational number integral at the primes of $m$. Then both sides must give **the same small integers separately**:
$
\begin{aligned}
D&=\langle\Psi(0,V)\rangle_{p^s}=\langle\Psi(0,U)\rangle_{q^w},\\
N&=\langle 8/V-1\rangle_{p^s}=\langle 1-8/U\rangle_{q^w}.
\end{aligned}
$
The moduli themselves are determined by $3s=\nu_p(U)+\nu_p(V-4)$ and $3w=\nu_q(V)+\nu_q(U-4)$. In particular these two sums must be divisible by 3. At primes above 3 the congruence for $D$ fails at the very next power on each side by (1). These necessary conditions do not establish that the residues must disagree.

## 4. A finite two-prime test

Assume now that the reduced ratio has just two primes. From [PRIME_CONCENTRATION.md, §6](PRIME_CONCENTRATION.md) and [ENDPOINT_SUPPORT.md, §3](ENDPOINT_SUPPORT.md), we can label these $p<q$ and write
$$
\{U,V\}=\{g p^a,g q^b\},\quad g\in\{1,2,4\},\quad a,b\ge1,\quad \gcd(a,b)=1.
$$
Here $a,b$ denote exponents, not the reduced numerator and denominator of $M/N$. Neither ordering is prescribed. Put $H_l=\max(1,\log l)$ with natural logarithms. The input estimates are
$$
N^2<V<U<N^5,\quad 0<|a\log p-b\log q|<3/N,\quad
\log N<12000 H_p H_q.
$$
If $R\le2^{34}$, then $q\le2^{34}$ and either $p=2$ or $pq\le2^{34}$. Since $H_p/\log p\le1/\log 2$ and $H_q=\log q\le34\log2$, we have $a,b<60000\cdot34<2^{21}$ (the same bound applies with the roles exchanged). The basic crossed conditions are
$$
gp^a\equiv4\pmod q,\qquad
gq^b\equiv4\pmod p\quad(p>2).
$$
They follow by evaluating the opposite quotient modulo each odd prime. Both powers must exceed $2^{52}$ since $g\le4$ and both quotients exceed $N^2$.

### 4.1. Why the short search is exhaustive

Set $A=2^{21}$. The first program uses integers $x,y$ approximating $2^{58}\log p,2^{58}\log q$ respectively, with error below 256 per value. The second uses $2^{58}\log_2 p,2^{58}\log_2 q$, with error below 4. A solution must have
$$
|ax-by|\le 2^{33}\quad\text{or respectively}\quad |ax-by|\le 2^{34},
$$
using $N\ge2^{27}$ and $3/\log 2<5$. In both cases $y>2^{58}$.

Here is an elementary justification using the continued fraction of $x/y$. Its convergents have consecutive determinant of absolute value one, and their signed errors $a'x-b'y$ alternate with decreasing absolute values by the Euclidean algorithm. Take the last convergent $b'/a'$ with $a'<A$. Its absolute error is at most that of any candidate $b/a$ with $0<a<A$. Indeed if its error is nonzero, express the candidate vector in the integer basis consisting of this convergent and the next. A nonzero coefficient on the next requires coefficients of opposite signs since its denominator is at least $A$. The errors then add in absolute value. A zero coefficient gives a multiple of the first vector. The terminal zero-error case is automatic.

Consequently any solution and this last convergent both have errors at most $2^{34}$, so $|ab'-a'b|y\le 2A\,2^{34}<y$. They coincide by coprimality. The primary program checks all convergents below the cap that pass its error cutoff. The audit checks only the last, recovering the numerator by nearest integer since the residual is less than $y/2$.

Next let
$$
e=\max\left(27,\left\lfloor\frac{\max(a\lfloor\log_2 p\rfloor,b\lfloor\log_2 q\rfloor)}5\right\rfloor\right).
$$
We have $N\ge2^e$. The tests therefore require residual at most
$$
256(a+b)+3\cdot2^{\max(0,58-e)}
\quad\text{or respectively}\quad
4(a+b)+5\cdot2^{\max(0,58-e)}.
$$
The programs apply the lower size and crossed congruence tests in different orders.

### 4.2. Rounding and enumeration

The primary program uses scale $S=2^{63}$ internally, truncating products down after scaling. To tabulate $\log(1+i/65536)$ it sums the first 32 terms of $2\operatorname{atanh}(z)$, $z=i/(131072+i)\le1/3$. The scaled tail is less than one by a geometric series. The error in the truncated square of $z$ is below two units. Inductively the odd powers have error below two units, since the next error is at most $2/9+2/3+1<2$. The 32 truncated divisions contribute under 64 units after doubling, and the odd-power errors contribute at most $4\sum_{j=1}^{63}1/j<24$. Thus each table error is below 100 units. For $n=2^k(1+i/65536)(1+u)$ with $0\le u<2^{-16}$ the remaining logarithm uses $u-u^2/2+u^3/3$. The scaled truncation tail is below one and the rounding error below seven units by the same product estimate. Even after adding $k\le34$ copies of the log-two table entry, the final shift by five gives error below 256.

The audit squares a normalized mantissa $f\in[1,2)$, extracts the bit $b$ with $f^2/2^b\in[1,2)$, and truncates this new mantissa downward in units $2^{-63}$. Each step changes the base-two logarithm by less than $2^{-62}$ by the derivative bound on $[1,2]$. Iterating the identity $2\log_2 f=b+\log_2 f_{\rm next}+\text{error}$ for 58 bits gives scaled error below $1+2^{58-62}<4$.

Both programs use unsigned 128-bit intermediates for large products. Scaled logarithms used by the Euclidean algorithms fit in 64 bits since $34\cdot2^{58}<2^{64}$. The primary program enumerates odd primes in odd-only blocks, sieving with primes up to $2^{17}$. The audit uses full blocks and generates its small primes by trial division. Both include $p=2$ separately for every odd $q$, and all odd $p<q$ with $pq\le2^{34}$. The endpoint $2^{34}$ is composite.

### 4.3. Counts

| Primary stage | Count |
| --- | ---: |
| Odd primes $q$ | 762,939,110 |
| Pairs $p<q$ | 2,893,843,384 |
| Convergents passing first cutoff | 12,135,222 |
| After height refinement | 493,999 |
| After the congruence modulo $q$ | 14 |
| After both applicable congruences | 1 |
| After the lower size test | 0 |

The lone residual tuple before the last test is $(p,q,a,b)=(2,2147483647,31,1)$, with $g=4$ possible modulo $q$. Both powers are too small. The audit obtains the same prime and pair counts and no unresolved candidates. This establishes $R>2^{34}$ in the indicated subcase.

## 5. Consequences for the height

Return to the notation $e,G$ in [ENDPOINT_WEIGHTS.md, §§2–3](ENDPOINT_WEIGHTS.md). Set $X=\log_2 N$, $Z=\log_2 M$. Every odd prime in $R$ must give a rise. Indeed each endpoint has a rise, and at any rise $3s-r\ge5$, so the prime cannot be accounted for by the common factor $g$. Only the designated prime on that side is left. For each odd rising prime the order of $e$ is at least $2r$, so $R^2\mid e$. The earlier bounds give
$$
R^2\le e<2 N^{(9t-11)/4},\qquad R\le G<4.1 N^{(29-15t)/4}\ \text{when } Q>25001,
$$
where the first inequality applies on both sides. Since $D>2^{34}+4$, either $5X-3Z>32$ or $3Z-5X>32$. On the low side combine three times the first inequality in $X,Z$ with $9Z-11X>268$ to get $4X>364$. On the high side combine five times the second with $29X-15Z>126$ to get $4X>286$.

If both primes are odd, $e$ is even. This is immediate for even centers. For odd centers both cubic quotients have the same order at 2. On the endpoint with upper order $s\ge2$ the lower order must be $r=3s-2$, since the common quotient order is at most two and the opposite lower order must then be one. Hence $\nu_2(M-N)=s$ and $\nu_2(e)=1+3s-(r+1)=2$. In either case $d$ is even by the descent (for odd centers the reduced numerator of $M/N$ is odd). Thus $4R\mid D-4$ and $4R\mid G$ by $G=4b^3-d(2a-6b-db^3h)$ in the descent notation. Also $2R^2\mid e$. The right sides 32, 268 and 126 in the preceding calculation improve to 34, 272 and 134, respectively, giving the last two bounds in section 1.

## 6. Reproduction and limitations

Run from the repository with Python 3, SymPy and a C++17 compiler supporting unsigned 128-bit integers. OpenMP is used only for parallelism. Keep assertions enabled.

~~~sh
python3 check_crossed_identity.py > /tmp/identity.out
diff -u check_crossed_identity.log /tmp/identity.out
g++ -O3 -std=c++17 -fopenmp check_crossed_primes.cpp -o /tmp/cross
OMP_NUM_THREADS=7 /tmp/cross > /tmp/cross.out
diff -u check_crossed_primes.log /tmp/cross.out
g++ -O3 -std=c++17 -fopenmp audit_crossed_primes.cpp -o /tmp/audit-cross
OMP_NUM_THREADS=7 /tmp/audit-cross > /tmp/audit-cross.out
diff -u audit_crossed_primes.log /tmp/audit-cross.out
~~~

[Identity checks](check_crossed_identity.py) · [Output](check_crossed_identity.log) · [Primary sieve](check_crossed_primes.cpp) · [Output](check_crossed_primes.log) · [Second sieve](audit_crossed_primes.cpp) · [Output](audit_crossed_primes.log)

The local examples and synthetic CRT data are consistency checks. Both sieves depend on the same theoretical bounds. The finite computation leaves unbounded prime products open and supplies no general upper bound on $D$. No solution of the general problem is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the computations under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
