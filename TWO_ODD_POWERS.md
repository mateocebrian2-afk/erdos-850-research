# Two odd primes with arbitrary exponents at the endpoints

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Computer-assisted argument for independent review

Let $x<y$ be positive integers with the same prime divisors at offsets $0,1,2$ respectively. Assume $x\mid y$ and $x+2\mid y+2$. Set
$$
m=x+1,\qquad n=y+1,\qquad
K=\frac{y-x}{\operatorname{lcm}(x,x+2)}.
$$
Assume $K$ is odd with exactly two distinct prime factors. The exponents in $K$ are unrestricted.

**Proposed theorem.** The middle cannot divide its partner. More precisely, for some labeling of the two odd primes we must have
$$
K=p^a q^b,\quad m=K q^r,\quad n=K p^t,\quad
K>10^8,\quad q^r>10^8,\quad r,t\ \text{positive and even}.
$$
In particular $x+1>10^{16}$. The remaining case has $x+1\nmid y+1$. There is no upper limit imposed on either start. This is a partial result for this specific pair of divisible positions.

This extends the [semiprime calculation](https://github.com/mateocebrian2-afk/erdos-850-research/pull/23) in the direction suggested by [Luis's dyadic argument](DYADIC_CLOSURE.md). It uses the singleton exclusion in [Section 1 of the smaller-start note](SMALLER_START_BOUND.md) and the [gap restriction](RECIPROCITY.md). It requires neither the numerical bound for smaller starts nor any conjectural height theorem.

## 1. Two possible center equations

The gap is even. Since $K$ is odd the endpoints are even, so $m$ is odd and $n-m=K(m^2-1)/2$. Every prime of $m$ divides the gap and is coprime to $(m^2-1)/2$. The singleton exclusion gives exactly the two primes of $K$ in the middle. At either such prime the valuation of the gap equals that of $K$. Whenever the valuations of $m$ and $K$ differ, the valuation of $n$ is their minimum.

At least one prime must grow in the center, so at that prime $p$ the exponents of $m$ and $K$ agree, say at $a$. They cannot agree at both primes, since $m=K$ would give $n/m=(m^2+1)/2>1$ coprime to $m$. Put
$$
P=p^a,\qquad K=Pq^b,\qquad m=Pq^d,\qquad r=|d-b|,\qquad Q=q^r.
$$
All exponents here are positive. Write $t=v_p(n)-a>0$. The alternatives are

| Case | Relation | Equation |
|---|---|---|
| Loss, $d>b$ | $m=KQ,\ n=Kp^t$ | $2p^t=m^2+2Q-1$ |
| Gain, $d<b$ | $K=mQ,\ n=mp^t$ | $2p^t=2+Q(m^2-1)$ |

The labels refer to the change from $d$ to $b$ in the gap multiplier. In both cases $p^t>P^2$ since $m\ge3P$, so $t>2a$. Subtracting the term containing $m^2$ gives the **exact** valuations
$$
v_p(2Q-1)=2a\quad\text{in loss},\qquad
v_p(Q-2)=2a\quad\text{in gain}. \tag{1}
$$

For an odd integer $z>1$ let $\epsilon_z\in\{1,-1\}$ be its sign modulo 4 and $u(z)=v_2(z-\epsilon_z)$. Write $\nu=v_2$, $\sigma=\epsilon_m$ and $w=u(m)=\nu(n-m)$. The reciprocity result excludes $w=2$, so $w\ge3$. We use
$$
u(z^j)=u(z)+\nu(j)
$$
by factoring out an odd power and then using successive differences of squares. Put $A=\nu(a), B=\nu(b), D=\nu(d), R=\nu(r), T=\nu(t)$.

## 2. Signs at the endpoints

The two quotients are
$$
C=\frac{n-1}{m-1}=1+K(m+1)/2,\qquad
E=\frac{n+1}{m+1}=1+K(m-1)/2 .
$$
Exactly one is even, namely $1+K(m+\sigma)/2$. The odd one exceeds 1. For an odd prime $\ell$ of $C$ we have $m\equiv n\equiv1$ and $K\equiv-1\bmod\ell$, by support equality and the formula for $C$. At an odd prime of $E$ these signs reverse. At every such prime
$$
Q\equiv-1,\qquad
p^t\equiv\begin{cases}-1 &\text{in loss},\\1 &\text{in gain}\end{cases}
\pmod\ell. \tag{2}
$$

**If the even quotient is a pure power $2^h$**, it exceeds $m+1\ge2^w$, hence $h>w$. In loss multiply the quotient by $Q$, and in gain use $K=mQ$ directly. As $m(m+\sigma)/2\equiv 1+2^{w-1}\bmod 2^w$ and this residue is its own inverse, both cases give
$$
Q\equiv -1+2^{w-1}\pmod{2^w}. \tag{3}
$$
In particular $r$ is odd and $q\equiv-1+2^{w-1}\bmod2^w$, by the odd-power formula for $\nu(q^r+1)$.

### Loss

The pure power case is impossible. Indeed $p^t\equiv Q\bmod2^w$ and hence $t$ is odd and $p$ has the same residue as $q$ in (3). Since $m=p^a q^{b+r}\equiv\sigma\bmod2^w$ and this common residue has order 2 but is neither sign, $a+b+r$ is even and $\sigma=1$. Thus $a+b$ is odd. At an odd prime of the odd quotient $E$, (2) makes the orders of $p,q$ both twice odd integers. Raising $K$ to an odd common multiple of the odd parts of those orders gives $(-1)^{a+b}=-1$, contrary to $K\equiv1$.

Now both signs of $K$ occur. At each prime in (2) the valuations of the orders of $p,q$ are $T+1,R+1$. Those for $p^a,q^b$ are therefore $\max(0,T+1-A),\max(0,R+1-B)$. If different, the order of the product has the larger valuation. This follows by taking the 2-parts in the cyclic group. The result cannot exceed 1 since $K$ is a sign. If both valuations are at most 1, the sign is fixed because each 2-part is determined, contradicting the two signs. Thus
$$
T-A=R-B=s\ge1. \tag{4}
$$
Both $r,t$ are even. Reduction at $p$ and $q$ in the center equation gives $(2/p)=1$ and $(-2/q)=1$ in Legendre notation. Hence $p\equiv1,7$ and $q\equiv1,3\bmod8$.

Here $D=B$ as $d=b+r$. Also $w=\nu(p^t-Q)$ is at least $\min(u(p)+A,u(q)+B)+s$. If $u(p)+A$ and $u(q)+B$ differed, the product $m=p^a q^d$ would give exactly their minimum for $w$, by reducing each factor relative to its sign. Thus they agree, say at $U$. Subtraction of $p^t-1$ and $Q-1$ of equal valuation gives $w\ge U+s+1$. As $m-K=K(Q-1)$,
$$
U=u(p)+A=u(q)+D,\qquad s=u(K)-U. \tag{5}
$$

### Gain

Here $w=\nu(p^t-1)=u(p)+T$. We claim $T>A$. Otherwise at every odd prime in (2) the order of $p^a$ is odd. The 2-part of the order of $q^b$ is fixed by $R,B$, so $K$ cannot take both signs. The even quotient must be a pure power of 2. Moreover $p^a\equiv1\bmod 2^w$ since the order of $p$ modulo $2^w$ is a power of two dividing $t$ and hence $a$. By (3), $m=p^a q^d$ being a sign modulo $2^w$ forces even $d$ and $\sigma=1$. Now $b=d+r$ is odd. At a prime of the odd quotient $E$, $q^b$ has order twice an odd integer, whereas $p^a$ has odd order. This contradicts $K\equiv1$.

Thus $t$ is even and $w>u(p)+A$. The same product argument for $m$ forces
$$
u(p)+A=u(q)+D,\qquad T\ge A+1. \tag{6}
$$
This step does not assume that both quotients have odd prime divisors in gain.

## 3. Two finite tests, each leaving exponents unbounded

We first show $Q>10^8$ in **both** cases, and $K>10^8$ in loss. These are separate enumerations. In gain $K>Q$ anyway. The proof of the theorem will then eliminate gain above the cutoff.

**With $Q$ fixed.** Enumerate odd prime powers $q^r\le10^8$, even $r$ only in loss. By (1) each positive even prime valuation in the indicated integer gives one candidate $p,a$. Now $D=u(p)+A-u(q)$ must be nonnegative. In loss require also the residue tests, $D<R$ and $T=A+R-D$. In gain we need only $2^{A+1}\mid t$. These tests determine $\sigma$ from $p^a q^d\bmod4$.

For each odd prime $\ell\mid Q+1$, excluding $p$, list $Pq^i$ modulo $\ell$ over $0\le i<2r$ of the parity of $d$. Since $q^{2r}\equiv1$, these values cover $m$. Put $\ell$ in the pool for $C$ if 1 occurs and for $E$ if $-1$ occurs. By (2) these pools cover all odd prime divisors. The odd quotient needs a nonempty pool. If $Q\equiv1\bmod4$ then $K\equiv\sigma\bmod4$ and the even quotient is exactly 2 modulo 4 since $w\ge3$. It too needs an odd prime. Otherwise let the even side use every positive power of 2.

**With $K$ fixed in loss.** Enumerate $p^a q^b\le10^8$ in both labelings. Use the residue tests and (4)–(5) to determine $R,T$. Here $\sigma=\epsilon_K$ and again the even quotient is 2 modulo 4. For $C,E$ take odd primes dividing $K+1,K-1$, respectively, at which the orders of $p,q$ have valuations $T+1,R+1$. Both pools must be nonempty.

**Local exclusion.** At odd primes $L\le499$ outside $\{p,q\}$ test the center equation and both quotient formulas simultaneously. For a required exponent valuation $j$ list all odd powers of the base raised to $2^j$. For a lower bound use all powers of that raised base. Thus with fixed $Q$ we vary $q^d,p^t$ and compute $m,K$ from them. With fixed $K$ we vary $q^r,p^t$ and compute $m$. Each quotient must belong to the residue set generated by its own pool with nonnegative exponents, times the allowed power of 2. Include zero if a generator is $L$. In the fixed-$Q$ test require also that a zero quotient has the corresponding lower endpoint zero modulo $L$. An empty list at one prime excludes the candidate. Separate primes need not use consistent choices, which only enlarges the lists.

| Enumeration | Candidates | Rejected before local tests | Largest local prime needed | Survivors |
|---|---:|---:|---:|---:|
| Gain, fixed $Q$ | 1,257,791 | 1,177,537 | 211 | 0 |
| Loss, fixed $Q$ | 74 | 72 | 13 | 0 |
| Loss, fixed $K$, ordered | 32,856,786 | 32,785,651 | 71 | 0 |

The [C++ enumeration](two_odd_powers.cpp) and [Python audit](audit_two_odd_powers.py) agree in every category. The audit generates candidate prime squares by progressions, calculates orders by direct power tests, and tests the unreduced gap identity. The two programs share the mathematics. Logs are [here](two_odd_powers.log) and [here](audit_two_odd_powers.log). Negative codes in the fixed-$K$ log indicate residues, unequal valuations and empty pools in order. With fixed $Q$ they indicate the initial valuation/residue tests, empty odd side and empty required odd part on the even side. Positive codes indicate the first obstructing prime.

## 4. Gain above the cutoff, short expansions

Suppose gain survives. Put $Y=q^d$, $S=p^{t/2}$, $z=Q/2$ and $\lambda=d/r$. From (1) we have $P^2\le Q-2$. Thus
$$
S^2=1-Q/2+P^2 QY^2/2,\qquad
S<QY/\sqrt2,\qquad S\equiv\delta\bmod Q
$$
for a sign $\delta$, since $Q$ is an odd prime power. Here $Q>10^8$.

We first show $d\ge r$. Write $S=jQ+\delta$ with $1\le j<Y/\sqrt2+1/Q$. Then
$$
P^2Y^2=2j^2Q+4\delta j+1.
$$
If $d<r$, then $\gcd(Y^2,Q)\ge3Y$ divides $4\delta j+1$. For $Y\ge7$ we have $4j+1<3Y$, and for $Y=5$ use $j\le3$. For $Y=3$ we have $j\le2$. Reducing the display modulo $P^2$ using $Q\equiv2$ gives $P^2\mid(2j+\delta)^2$, hence $P\le5$. This contradicts $2Q-3\le P^2Y^2\le225$.

Let $L=\lfloor2\lambda\rfloor\ge2$ and $f(Z)=\sqrt{1-Z}$ with constant term 1. Since $Q^{L+1}\mid QY^2$, the truncation $f_L$ through degree $L$ satisfies
$$
\delta S\equiv f_L(z)\pmod{Q^{L+1}}. \tag{7}
$$
All coefficients have denominators powers of 2. Indeed the coefficient of $Z^i$ for $i\ge1$ is $-\mathrm{Cat}_{i-1}/2^{2i-1}$, with $\mathrm{Cat}_j=\binom{2j}{j}/(j+1)$. The squares agree and the sum of the two proposed roots is 2 modulo $q$, giving (7).

For $2\le L\le17$ multiply (7) by $M=2^{3L-1}$. The resulting integer difference cannot be zero,
$$
M f_L(z)=M-\sum_{i=1}^L \mathrm{Cat}_{i-1}8^{L-i}Q^i .
$$
The last term has strictly lower valuation at 2 than every preceding term, since consecutive Catalan valuations increase by at most 1 by the ratio formula. Its valuation is below $\nu(M)$, so $M f_L(z)$ cannot equal $M\delta S$.

Yet $MS/Q^{L+1}<2^{3L-1}/10000^{L-1}<1/2$ since $\lambda<(L+1)/2$. The other absolute value divided by $Q^{L+1}$ is at most
$$
\frac{M}{Q^{L+1}}+\frac{35357670}{Q-8}<1/2
$$
by the largest Catalan number needed. This contradicts (7).

## 5. Gain above the cutoff, unbounded orders

For $L\ge18$ the simple truncation eventually costs too many powers of 2. Use two neighboring Padé approximants. Set $j=\lfloor L/4\rfloor$, $i=L-j$. For either pair
$$
(h,k)=(i,j),\ (i-1,j+1)
$$
define the polynomials
$$
B_{h,k}(Z)=\sum_{b=0}^k(-1)^b\binom{h-1/2}{b}\binom{L-b}{h}Z^b,
\qquad A_{h,k}(Z)=[B_{h,k}(Z) f(Z)]_{\le h}.
$$
We will use
$$
B_{h,k} f-A_{h,k}=O(Z^{L+1}),\qquad
[Z^h]A_{h,k}=(-1)^h\binom{k+1/2}{h}\ne0. \tag{8}
$$
Here the order is formal. To verify both identities, for degrees through $L$ the product $B_{h,k} f$ is the coefficient of $X^h$ in
$$
(1+X)^{k+1/2}(1+X-Z)^{h-1/2}(1-Z)^{1/2}.
$$
Expand first in $Z$ in the middle factor. Indices $b>k$ through $L$ contribute zero because $\binom{L-b}{h}=0$. Alternatively expand that factor in $X$. Taking the coefficient now gives
$$
\sum_{b=0}^h\binom{k+1/2}{h-b}\binom{h-1/2}{b}(1-Z)^{h-b},
$$
proving (8). Since both denominators have exact listed degree, $A_{i,j}B_{i-1,j+1}-A_{i-1,j+1}B_{i,j}$ has degree exactly $L+1$ and vanishes through degree $L$ by (8). It is therefore a nonzero monomial. In particular at $z=Q/2$ at least one of the two differences $A(z)-\delta S B(z)$ is nonzero.

For each pair the integer
$$
I_{h,k}=8^i\big(A_{h,k}(z)-\delta S B_{h,k}(z)\big)
$$
is divisible by $Q^{L+1}$ from (7)–(8). For integrality, the coefficients of degree $b$ in $(1-Z)^{h-1/2}$ have denominator dividing $4^b$, by multiplying $(1-Z)^h$ by $(1-Z)^{-1/2}$ and using central binomial coefficients. The same denominator bound holds for $f$, and is preserved under products. Evaluation at $Q/2$ thus costs at most $8^i$.

Each coefficient of $A$ or $B$ has absolute value at most $2^{h+L}$. Indeed $k\le h$, the absolute binomials in $B$ are bounded by $\binom hb$ and $2^L$, and all coefficients of $f$ are at most 1 in absolute value. Summing geometric series and using $S<Q^{1+\lambda}$ gives
$$
|I_{h,k}| \le 2^{4i+L+2} Q^{\max(i,j+2+\lambda)}.
$$
The gap from the exponent of $Q$ to $L+1$ is greater than or equal to $L/4-3/2$. For all $L\ge18$,
$$
4i+L+2\le4L+5<26(L/4-3/2),\qquad Q>2^{26}.
$$
Hence both integers are smaller in absolute value than $Q^{L+1}$ and both must vanish. This contradicts the determinant. This finishes gain for **every** $d,r$, and proves the claim together with the two sieves.

## 6. Reproduction and limits

From the repository root with C++17 and Python 3.9 or later, keep assertions enabled. The Python audit reads the checked-in C++ log.

```sh
g++ -O3 -std=c++17 two_odd_powers.cpp -o /tmp/two_odd_powers
/tmp/two_odd_powers > /tmp/two_odd_powers.log
diff -u two_odd_powers.log /tmp/two_odd_powers.log
python3 audit_two_odd_powers.py > /tmp/audit_two_odd_powers.log
diff -u audit_two_odd_powers.log /tmp/audit_two_odd_powers.log
python3 check_two_odd_pade.py > /tmp/check_two_odd_pade.log
diff -u check_two_odd_pade.log /tmp/check_two_odd_pade.log
```

The [additional checks](check_two_odd_pade.py) cover degrees 18 through 160 and samples of lifted roots, including cases where a denominator's constant term vanishes modulo the prime. See the [output](check_two_odd_pade.log). They supplement the all-degree identity in Section 5.

In loss, $S^2\equiv -1/2+Q$ modulo a large power of $q$. The constant term has no rational square root, so the integer linear forms of Section 5 are unavailable as written. The case $K,Q>10^8$ in loss, even multipliers and other choices of two divisible positions are not settled by this note. No resolution of Erdős #850 is claimed.
