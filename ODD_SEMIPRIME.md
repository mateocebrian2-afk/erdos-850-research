# Odd semiprime multipliers at the two endpoints

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Proposed computer-assisted exclusion

Let $x<y$ be positive integers with equal prime supports at corresponding offsets $0,1,2$. Assume $x\mid y$ and $x+2\mid y+2$. Set

$$
m=x+1,\qquad n=y+1,\qquad K=\frac{n-m}{\operatorname{lcm}(m-1,m+1)}.
$$

**Claim.** If $K$ is the product of two distinct odd primes, then $K>100\,000\,000$. Neither $m$ nor $n$ has a search limit. At every height, the two primes can be labeled $p,q$ with $q\equiv1\bmod8$ and $p\equiv\pm1\bmod8$. Section 3 gives stronger necessary conditions.

This studies a family left by Luis's [two odd primes argument](DYADIC_CLOSURE.md). It uses the [singleton exclusion](SMALLER_START_BOUND.md) in Section 1 of that note on smaller starts and the [gap restriction](RECIPROCITY.md) in Section 1 of the reciprocity note. It does not use a numerical lower bound for $x$, the dyadic computation, or a conjectural height estimate.

## 1. The central equation

The centers have the same parity. If $m$ were even then the endpoint lcm would be odd, contradicting odd $K$. Thus $m$ is odd and $n-m=K(m^2-1)/2$. Every prime of $m$ divides the gap and is coprime to $(m^2-1)/2$. The middle has at least two primes by the singleton exclusion, so its primes are exactly those of $K$. In particular $\gcd(m,n)=\gcd(m,n-m)=K$. The coprime integers $m/K,n/K$ are supported on these two primes.

If $m=K$, then $n/K=(m^2+1)/2>1$ is coprime to $m$, impossible. Since $n/K>m/K>1$, choose the labeling so that

$$
K=pq,\quad m=Kq^r,\quad n=Kp^t,\quad
2p^t=m^2+2q^r-1,\qquad r,t\ge1. \tag{1}
$$

Write $\nu=v_2$. Choose $\sigma\in\{1,-1\}$ with $m\equiv\sigma\bmod4$, and put $w=\nu(m-\sigma)=\nu(n-m)$. The reciprocity result excludes $w=2$, so $w\ge3$. Consequently $p^t\equiv q^r\bmod 2^w$.

The endpoint quotients are

$$
C=\frac{n-1}{m-1}=1+K(m+1)/2,\qquad
D=\frac{n+1}{m+1}=1+K(m-1)/2.
$$

They exceed 1. Exactly one is even, namely $1+K(m+\sigma)/2$.

## 2. Both quotients have odd prime divisors

Suppose the even quotient equals $2^h$. Since $K\ge15$ and $m\ge15$, it exceeds $m+1\ge 2^w$. Multiply its equation by $q^r$ and use $Kq^r=m$ to obtain

$$
q^r\equiv -m(m+\sigma)/2\equiv -1+2^{w-1}\pmod{2^w}.
$$

The last step follows by expanding $m=\sigma+2^w z$ with $z$ odd. This is also the residue of $p^t$. Both powers are $3\bmod4$, so $r,t$ are odd. An odd power of a number congruent to $-1\bmod4$ preserves the valuation of that number plus one, by factoring the sum. Thus $\nu(p+1)=\nu(q+1)=w-1$. Now $q^2\equiv1\bmod 2^w$, so $m=pq^{r+1}\equiv p\equiv -1+2^{w-1}\bmod 2^w$. This contradicts $m\equiv\sigma\bmod2^w$ for $w\ge3$.

## 3. Orders and signs

If an odd prime $\ell$ divides $C$, support equality gives $m\equiv n\equiv1\bmod\ell$, hence $K\equiv-1\bmod\ell$ by the formula for $C$. Similarly a prime of $D$ gives $m\equiv n\equiv-1$ and $K\equiv1$. In **both** cases

$$
p^t\equiv q^r\equiv-1\pmod\ell.
$$

For an element with a power equal to $-1$, its order divides twice the exponent but does not divide the exponent. Thus the valuations of the orders of $p,q$ are $\nu(t)+1,\nu(r)+1$. If they differ, the order of $pq$ has the larger valuation (take the 2-parts in the cyclic group), impossible since $pq\equiv\pm1$. If both valuations were 1, the 2-parts would both equal $-1$, impossible at an odd prime of $C$. We have proved

$$
s=\nu(t)=\nu(r)\ge1.
$$

Equation (1) gives $2q^r\equiv1\bmod p$ and $2p^t\equiv-1\bmod q$. By the supplementary laws, 2 is a square modulo $p$ and $-2$ is a square modulo $q$, so $p\equiv1,7$ and $q\equiv1,3\bmod8$. Since $m=pq^{r+1}\equiv\sigma\bmod8$ and $r+1$ is odd, $q\equiv1$ and $p\equiv\sigma\bmod8$.

Put $u=\nu(q-1)$ and $v=\nu(p-\sigma)$. By factoring successive differences of squares, $\nu(q^r-1)=u+s$ and $\nu(p^t-1)=v+s$. Thus $w=\nu(p^t-q^r)\ge\min(u,v)+s$. If $u\ne v$ then $m=pq^{r+1}$ gives $w=\min(u,v)$, a contradiction. When $u=v$ the equal valuations in the difference give $w\ge u+s+1$. Subtract $K(q^r-1)$ from $m-\sigma$ to get

$$
u=v,\qquad s=\nu(K-\sigma)-u.
$$

In particular $K\equiv\sigma\bmod 8$, so the even quotient is exactly 2 modulo 4. Every odd prime of $C$ divides $K+1$ and every odd prime of $D$ divides $K-1$. Both orders at such a prime must have valuation precisely $s+1$.

## 4. Finite exclusion with unbounded exponents

For each ordered assignment of $p,q$, the preceding tests determine $s$ or exclude the assignment. Form the two pools of allowed odd primes from $K+1,K-1$ using the order test. Reject an empty pool. For each auxiliary odd prime $L\nmid K$, work modulo $L$.

* The possible values of $p^t$ are the odd powers of $p^{2^s}$, and likewise for $q^r$. For each latter value $a$ put $m=Ka$. Require $m^2+2a-1$ to be twice an allowed value of $p^t$.
* Independently allow every product of nonnegative powers of the primes in each pool, multiplied by 2 on the even side. Include zero if the pool contains $L$. Test $1+K(m+1)/2$ and $1+K(m-1)/2$ against these sets for the **same** value of $a$.

An empty list modulo any one prime is conclusive. The [first enumeration](odd_semiprime.py) uses modular powering and subgroups. The [second](audit_odd_semiprime.py) uses a factor table, repeated squaring for the orders, direct odd exponent classes, and closure under multiplication for the pools. These are two implementations of the same proof.

| Stage | Assignments excluded |
|---|---:|
| Residues and valuations | 28,008,054 |
| Empty odd prime pool | 775,206 |
| Local test, largest needed prime 71 | 66,532 |
| Remaining | 0 |

Both runs count 14,424,896 distinct products and test both assignments. See the [run log](odd_semiprime.log) and [audit log](audit_odd_semiprime.log). Run `python3 odd_semiprime.py` and `python3 audit_odd_semiprime.py` with assertions enabled. Both use the standard library only.

**Relation to the power-ratio approach.** Here the reduced gap is $1/(2q^r)$, while $p^2\mid 2q^r-1$ by (1). Thus $m=pq^{r+1}<\sqrt{2}\,q^{2r}$ since $r\ge2$. The gap denominator exceeds $\sqrt m$, so the degree-24 bound in [PR 22](https://github.com/mateocebrian2-afk/erdos-850-research/pull/22) by itself cannot exclude this branch. The order and quotient conditions bypass that obstacle for the stated range.

This leaves larger products, prime powers within the multiplier, and choices of divisible positions other than the two endpoints. Independent review is pending.
