# A cubic radical obstruction from the two endpoint quotients

Mateo Cebrián Fraile · 24 December 2026 · Erdős #850 · Proposed reduction for independent review

Let $x<y$ be positive integers with the same set of prime divisors at each corresponding offset $0,1,2$. Assume
$$
 x\mid y,\qquad x+2\mid y+2,\qquad x+1\nmid y+1,\qquad
 K=\frac{y-x}{\operatorname{lcm}(x,x+2)}
$$
with $K$ odd and supported on exactly two primes, with arbitrary positive multiplicities. Write $m=x+1$, $n=y+1$ and
$$
 C_\epsilon=\frac{n-\epsilon}{m-\epsilon}\quad(\epsilon=\pm1),\qquad
 \mathcal R=\operatorname{rad}(C_{-1} K C_1).
$$
Here the radical multiplies the distinct prime divisors.

**Reduction independent of any abc estimate.** Such a pair would produce a coprime positive integer triple satisfying
$$
 \boxed{C_{-1}+K=C_1,\qquad C_1>m^{1/66}\mathcal R^3.} \tag{1}
$$
The proof is analytic for $W\ge680$, including $W=2210$ for every distribution of prime powers between the endpoints. Below 680 it uses a small exact calculation on exponents only. It needs no prior numerical exclusion of starts, no Runge estimate and no bound on witness multiplicities.

**Conditional consequence.** Assume the constant-free inequality

$$
 \text{(J)}\quad c<\operatorname{rad}(abc)^3
 \quad\text{for positive coprime integers }a+b=c.
$$

Then (1) excludes this whole loss case. Combining with the separate computer-assisted gain exclusion in [PR 25](TWO_ODD_POWERS.md) would remove the middle nondivisibility assumption. The other hypotheses remain essential to the argument. This does not resolve #850.

**Source and verification boundary.** The related [four-term Erdős–Woods preprint, v2](https://hexagonmath.org/pdf/2612.04228v2) led us to Quanxi Ju, [The Inequality $c < \operatorname{rad}(abc)^3$ for All $abc$-Triples, v2](https://hexagonmath.org/2612.03879v2), [Theorem 1.1 and §2](https://hexagonmath.org/pdf/2612.03879v2). Four-term injectivity by itself gives no three-term exclusion. We use only the stated inequality (J) in the conditional consequence. Ju reports a [Lean deduction](https://github.com/fbhou/abc-cubic-certificate) from an external spectral inequality. That spectral input lies outside the reported formalization. We have not independently verified the input or the Lean development.

## 1. Elementary reduction

We give details to separate the argument from the numerical parts of [PR 26](LOSS_ORDERS.md) and [PR 30](FINITE_LOSS.md). The gap is even by matching at 2. Odd $K$ therefore forces even endpoints, odd $m,n$ and
$$
 n-m=K(m^2-1)/2,\qquad C_\epsilon=1+K(m+\epsilon)/2.
$$
This gives the sum in (1). Both quotients are 1 modulo $K$, so the three terms are pairwise coprime.

Every prime of $m$ divides $n$ and the gap, hence divides $K$. At least one valuation drops since $m\nmid n$, and another rises since $n>m$. At each of the two primes the valuation of $K$ equals the smaller of the two center valuations. Grouping common exponent factors into the bases at the rising and falling primes gives
$$
 K=A^aB^b,\quad m=KQ,\quad n=KZ,\quad Z=A^T,\quad Q=B^R,
 \qquad 2Z=m^2+2Q-1. \tag{2}
$$
Here $A,B$ are powers of distinct odd primes, $a,b,T,R>0$ and $\gcd(a,T)=\gcd(b,R)=1$. For $P=A^a$ we have $Z>m^2/2>P^2$, hence $P^2\mid 2Q-1$. Thus $Q>P^2/2$, $m>3P^3/2$, $Z>P^6$ and $T>6a$.

For an odd prime dividing $C_\epsilon$, support equality gives $m\equiv n\equiv\epsilon$, whence
$$
 K\equiv-\epsilon,\qquad Z\equiv Q\equiv-1. \tag{3}
$$

### Parity

Write $m\equiv\sigma\bmod4$, $\sigma=\pm1$, and $w=\nu_2(m-\sigma)=\nu_2(n-m)$. We recall why $w\ge3$. First $mn\equiv1\bmod4$. Choose $s=\pm1$ with $m+s=2H$, $H$ odd. Both centers equal $-s$ modulo $H$ by endpoint divisibility, and every prime of $mn$ divides $m$. Jacobi reciprocity gives $(H/mn)=(mn/H)=1$ and $(2H/mn)=(s/mn)=1$. Therefore $(2/mn)=1$, so $mn\equiv1\bmod8$ and $m\equiv n\bmod8$.

The even quotient $C_\sigma$ exceeds $m+1\ge2^w$. If it were a power of 2, multiplying by $Q$ would give
$$
 Z\equiv Q\equiv -m(m+\sigma)/2\equiv-1+2^{w-1}\pmod{2^w}.
$$
Here $Z-Q=(n-m)/K$. This residue is 3 modulo 4 and has order two, so $T,R$ are odd and $A,B$ have this same residue by invertibility of odd powering. Since $m=A^aB^{b+R}$ is a sign modulo $2^w$ and the residue is neither sign, $\sigma=1$ and $a+b$ is odd. At an odd prime of $C_{-1}>1$, (3) gives $K^{TR}\equiv(-1)^{a+b}=-1$ although $K\equiv1$.

Thus both signs in (3) occur. The 2-adic valuations of the orders of $A^a,B^b$ at any such prime are
$$
 \max(0,1+\nu_2(T)-\nu_2(a)),\qquad
 \max(0,1+\nu_2(R)-\nu_2(b)).
$$
Indeed $A^T,B^R$ have order two. If the displayed numbers differ and the larger exceeds one, the product has that larger order valuation, impossible for a sign. If both are at most one, the two components of 2-power order are fixed signs, so their product cannot take both signs. The numbers must be equal and exceed one. By coprimality $a,b$ are odd and $\nu_2(T)=\nu_2(R)\ge1$. In particular every odd prime of either quotient is 1 modulo 4. Also $2Q\equiv1$ modulo the prime below $A$ and $Q$ is a square, so that prime is neither 3 nor 5. Thus $A\ge7$, $B\ge3$.

### Two distinct prime divisors of W

Put
$$
 h=\gcd(T,R),\quad i=T/h,\quad j=R/h,\quad
 W=hij+aj+3bi.
$$
Here $h$ is even, $i,j$ are odd, $W$ is even and $K^{hij}=Z^{aj}Q^{bi}$.

For either sign, $C_\epsilon>m+1\ge m-\epsilon$. Since $Q$ is an odd square, $K\equiv m\equiv\sigma\bmod4$, hence $C_\sigma\equiv2\bmod4$. The other quotient is odd. Thus some odd prime $\ell$ has $\nu_\ell(C_\epsilon)>d=\nu_\ell(m-\epsilon)\ge1$, where support equality gives positivity. For $u=\epsilon m-1$ work modulo $\ell^{d+1}$. Then $u^2=0$ at this precision, $n\equiv\epsilon$ and
$$
 K\equiv-\epsilon(1-u/2),\qquad Z\equiv-(1+u/2),\qquad Q\equiv-(1+3u/2).
$$
Substitution in the identity for $K^{hij}$ cancels the signs and gives $Wu/2\equiv0$. Thus $\ell\mid W$. The two primes are distinct since the endpoints differ by 2. In particular $W$ has at least two distinct prime divisors congruent to 1 modulo 4. We need no further local tests.

## 2. A signed relation for the radical

Let $D=\operatorname{rad}(C_1C_{-1})$. We have $\mathcal R=D\operatorname{rad}(K)\le DAB$. By (3), including the automatic congruences modulo 2,
$$
 A^T\equiv B^R\equiv -1,\qquad K^2\equiv1\pmod D.
$$
Raising $K$ to $R$ gives $A^{aR}\equiv-1$ since $b$ is odd. As $\gcd(T,aR)=h$ and $i,aj$ are odd, Bézout coefficients for $i,aj$ have odd sum. Thus $A^h\equiv-1$. Raising $K$ to $T$ similarly gives $B^h\equiv-1$.

Consider the units modulo $D$ up to a **single global sign**. The subgroup generated by $A,B$ there has order at most $2h$. Indeed it is an image of $(\mathbb Z/h\mathbb Z)^2$ with $(2a,2b)$ in the kernel. This vector has order $h/2$ by $\gcd(a,h)=1$. This argument works for composite $D$.

Set
$$
 t=T/2,\quad v=R+b,\quad L=\log m,\quad U=\log A,\quad V=\log B.
$$
We have $t\ge4$, $v\ge3$, $U<L/t$ by $Z<m^2$ in (2), and $V<L/v$ by $m=A^aB^v$. Call $\delta$ admissible if $D\le 2\exp(\delta L)$. Then
$$
 \delta=\min\left(\frac ht,\frac hv,2\sqrt{\frac{2h}{tv}}\right) \tag{4}
$$
is admissible. The first two bounds follow from $D\mid A^h+1,B^h+1$. For the third, form the positive integers $A^uB^w$ for
$$
 0\le u\le\lfloor\sqrt{2hV/U}\rfloor,\qquad
 0\le w\le\lfloor\sqrt{2hU/V}\rfloor .
$$
There are more than $2h$ choices. Two agree up to sign modulo $D$ and are distinct as integers by unique factorization. Their nonzero sum or difference is divisible by $D$ and has absolute value at most $2\exp(2\sqrt{2hUV})$.

For the finite check one can instead use **any** nonzero pair $(u,w)\equiv k(2a,2b)\pmod h$. Then $A^uB^w\equiv\pm1\bmod D$. Clearing negative powers and using unique factorization as above gives the admissible value
$$
 \delta=\max\left(\frac{|u|}{t},\frac{|w|}{v},
                   \left|\frac ut+\frac wv\right|\right). \tag{5}
$$
Indeed the two integers have logarithms at most $L$ times the weighted sums of the positive and negative parts respectively. The larger of those two bounds is (5) times $L$.

## 3. Comparing the sizes

As $C_1>m^2/(2B^R)$ and $\mathcal R\le DAB$, we obtain
$$
 \log(C_1/\mathcal R^3)> (2-S)L,\qquad
 S=\frac3t+\frac{R+3}v+3\delta+
       \min\left(\frac{3}{2t},\frac3v\right). \tag{6}
$$
In fact the constant cost is $4\log 2/L$, bounded by the last minimum since $m>7^t$, $m>3^v$, $7^3>2^8$ and $3^3>2^4$. It suffices to show $S\le131/66$.

### All W at least 680

Put $q=\min(t,v)$, $z=\max(t,v)$, $\rho=R/v$ and
$$
 \omega=\frac{Wh}{tv}=6-(4-a/t)\rho\le F(\rho)=6-\tfrac{11}3\rho
$$
by $T>6a$. With (4) we have
$$
 S\le \rho+\frac3q+\frac6z+
       \min\left(\frac{3\omega q}{W},\sqrt{\frac{72\omega}{W}}\right).
$$

* If $q\ge19$, the upper bound $\rho+9/19+\sqrt{72F(\rho)/680}$ increases on $[0,1]$ since its derivative is at least $1-132/\sqrt{680\cdot168}>0$. At 1 it is less than $1+9/19+1/2<131/66$.
* If $3\le q\le18$, use $1/z=\omega q/(Wh)$ and $h\ge2$ to get $S\le\rho+3/q+6F(\rho)q/680$. This increases with $\rho$ since $22q<680$. For $4\le q\le18$ the bound at $\rho=1$ is $1+3/q+14q/680$, convex in $q$ and below $131/66$ at both ends. For $q=3$ we have $v=3$, $R=2$. Substitution gives at most $2/3+1+64/680<131/66$.

This already proves (1) using the $W\ge680$ conclusion of [PR 32](MULTIPLICITIES.md). The next check gives a separate route with much smaller computational prerequisites.

### All W below 680

The [checker](cubic_quotients.py) and [output](cubic_quotients.log) use only integers and rational numbers. Run `python3 cubic_quotients.py` from the repository root.

1. Enumerate even $W<680$ with at least two distinct prime divisors equal to 1 modulo 4. For even $h$ and coprime odd $i,j$ with $hij<W$, take $T=hi,R=hj$ and loop over positive $a<T/6$ coprime to $T$. Keep $b=(W-(T+a)j)/(3i)$ when positive, integral and coprime to $R$.
2. Independently loop over even $T,R<680$ (both are at most $hij$), recover $h$ by gcd, require odd reduced exponents and loop over $a,b$ directly. Compute $W$ and test membership in the union of multiples of $2p_1p_2$ for the qualifying prime pairs. Both lists agree on all **16,294** tuples. They overcount the candidates from earlier local tests.
3. For each tuple use $(h,0),(0,h)$ and the two nearest representatives on either side of zero in each coordinate of $k(2a,2b)$ modulo $h$, $1\le k<h/2$. Minimize (5) over this list. Optimality is unnecessary. The checker verifies membership of the selected pair separately by evenness and $bu\equiv aw\bmod h$ since $a$ is invertible modulo $h$. It recomputes (6) using positive and negative parts.

The largest certified $S$ is $131/66$ at $(W,T,R,a,b)=(170,66,2,5,1)$ using $(u,w)=(2,0)$. Here $3/33+5/3+6/33+3/66=131/66$. This establishes (1), including the strict inequality in the boundary case by (6).

## 4. Scope of the contradiction

Only now invoke (J) on $(C_{-1},K,C_1)$. It gives $C_1<\mathcal R^3$, contradicting (1). Even an upper bound $C_1\le\mathcal R^3$ restricted to these triples would suffice. Proving that restricted inequality independently would remove the external dependency. Extra primes in $K$ need not be controlled by the two center powers, so the bound on the subgroup in Section 2 cannot simply be assumed for general multipliers.
