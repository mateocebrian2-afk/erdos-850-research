# Two logarithms in the short-relation case

This is a paper proof. The argument uses a single interpolation determinant
and the real Taylor estimate [taylor85](Taylor85.lean). All logarithms are natural.

## Input and conclusion

Let $p$ be prime and let $d,M,E,T$ be positive integers. Put $P=\log p$,
$L=\log d$ and $h=\lceil L\rceil$. Suppose that
$$
 P>3\cdot10^7,\qquad 45\le L<0.83P,\qquad 0.99d\le M\le d,
 \qquad E\log 2\le dP,\qquad T\le (L+4)^2P,
$$
$$
 0<\Lambda=M\log p-E\log 2-T\log 3<\exp(-0.3dP).
$$

Then no integers $\alpha,\beta,\gamma$ satisfy
$$
 \alpha E+\beta T=\gamma M,\qquad
 0<\max(|\alpha|,|\beta|)\le H
$$
where $H=1000h$. There is no restriction on the size of $\gamma$.

## 1. Reduce to two rational bases

For a positive rational $Z=u/v$ in lowest terms, put
$\sigma(Z)=\log u+\log v$. Assume that a relation as above exists.
We construct positive rationals $X,Y$, a positive integer $S$, and an
integer $1\le j\le H$ such that
$$
 \log X=\frac{S}{M}\log Y+\epsilon,\qquad
 \epsilon=\frac{j\Lambda}{M},\qquad v_p(X)=j,\qquad v_p(Y)=0.
$$

* If $\alpha\ne0$, let $j=|\alpha|$, $\eta=\operatorname{sgn}(\alpha)$,
  $X=p^j 2^{-\eta\gamma}$, $Y=3^j 2^{-\eta\beta}$, $S=T$.
* Otherwise let $j=|\beta|$, $\eta=\operatorname{sgn}(\beta)$,
  $X=p^j 3^{-\eta\gamma}$, $Y=2^j$, $S=E$.

The displayed identity follows by substitution. Use the constants
$(a_0,b_0,c_0)$ in the following table.

| Case | $\sigma(X)/(HP)\le a_0$ | $\sigma(Y)/H\le b_0$ | $S/(MP)\le c_0$ |
|---|---:|---:|---:|
| $\alpha\ne0$ | 2.02 | 1.8 | $10^{-8}$ |
| $\alpha=0$ | 1.01 | 0.7 | 1.46 |

Indeed $(L+4)^2/(0.99d)<10^{-8}$, since this expression decreases with
$L$ and the estimate holds at 45. In the first case
$|\gamma|\log 2\le H(E+T)\log 2/M$, while in the second
$|\gamma|\log 3=jT\log 3/M$. We also have
$|\log Y|\le\sigma(Y)$.

We will use
$$
 \gcd(M,S)\le3H.
$$
To see this, let $g=\gcd(M,E,T)$. If $g\ge4$, the positive integers
$p^{M/g}$ and $2^{E/g}3^{T/g}$ differ by at least 1, so that
$$
 1\le p^{M/g}(1-e^{-\Lambda/g})
 \le e^{dP/4}\Lambda/g<1,
$$
a contradiction. Now $\gcd(M,T)$ divides $\alpha E$ and its gcd with $E$
is $g$, giving the claim when $\alpha\ne0$. For $\alpha=0$, use
$\gcd(M,E)\mid\beta T$ instead.

## 2. Dimensions and the nonzero integer

Take
$$
 W=5h,\qquad J_0=200H,\qquad R=\lceil 200WHP\rceil,\qquad
 V=WJ_0,\qquad K=RJ_0,\qquad N=KW=RV,\qquad J=N/4.
$$
Here $J$ is integral because $4\mid J_0$. We have $R\le200.01WHP$ and
$$
 N\le1.001\cdot10^{12}h^4P,\qquad 3J<0.10dP. \tag{1}
$$
In fact, $\tfrac34(1.001\cdot10^{12})(L+1)^4e^{-L}$ is decreasing
for $L\ge45$ and is below $0.097$ at 45, using $e>2.71828$.
The same comparison gives $600H^2<0.99d$.

Use columns $(r,v)$ for $0\le r<R$, $0\le v<V$. Write
$$
 n=Mr+Sv,\qquad z=\frac nM,\qquad Z=Y^rX^v=u_{r,v}/v_{r,v}
$$
with coprime positive numerator and denominator. Take the determinant
$\Delta$ with rows $0\le i<K$, $0\le l<W$ and integer entries
$$
 \binom ni\, u_{r,v}^{\,l} v_{r,v}^{\,W-1-l}.
$$

Every $n$ satisfies $0\le n<M(R+1.46VP)<p$. Indeed
$M(R+1.46VP)< 3\cdot10^6 d h^2P$, whose logarithm is at most
$0.83P+\log(3\cdot10^6)+3\log P<P$. Within a block of $J_0$ consecutive
$v$-levels all $K$ integers $n$ are distinct. Equality would imply
$M/\gcd(M,S)\mid v-v'$, and
$M/\gcd(M,S)\ge0.99d/(3H)>J_0$. It then implies $r=r'$ as well.

Group the rows by $l$. A determinant term contains the explicit factor
$p^{j\sum lv}$ because $v_p(Z)=jv$. By the rearrangement inequality the
least possible exponent assigns the smallest $J_0$ levels $v$ to the
largest $l$, the next $J_0$ levels to the next largest $l$, and so on.
Indeed any strict inversion relative to this order increases the sum.
Each level contains $R$ columns and each group contains $J_0R$ rows,
so the minimizing assignment of columns to groups is unique.
After removing this common power of $p$ and reducing modulo $p$,
the contribution of the minimizing terms is, up to sign and unit
factors, a product of the corresponding block determinants
$$
 \det\left[\binom{n_j}i\right]_{0\le i<K,\,1\le j\le K}
 =\frac{\prod_{j<k}(n_k-n_j)}{\prod_{i=0}^{K-1} i!}.
$$
Each block determinant is a unit modulo $p$, since $K\le p$ and the
nodes in the block are distinct modulo $p$. All other assignments
contribute zero after this reduction. Thus $|\Delta|\ge1$.

## 3. Approximate by polynomials of small rank

Let $\lambda=\log Y$, $A=R+c_0VP$ and choose $z_*=0$ if
$\lambda\ge0$, $z_*=A$ otherwise. All $z$ lie in $[0,A]$. Put
$$
 x=l\lambda(z-z_*),\qquad \delta=lv\epsilon.
$$
For each entry the chosen rational bases give the exact expression
$$
 \binom ni\,u_{r,v}^{\,l}v_{r,v}^{\,W-1-l}
 =v_{r,v}^{\,W-1}\exp(l\lambda z_*)\binom{Mz}i\exp(x+\delta).
$$
Here $0<\exp(l\lambda z_*)\le1$. Moreover
$$
 0\le x\le W b_0 H(R+c_0VP)
 \le \frac{b_0(1+c_0)}{200}N <0.07J,
$$
since $b_0(1+c_0)\le1.81$ in both cases. The perturbation satisfies
$$
 0\le\delta\le\frac{WVH}{M}\exp(-0.3dP)\le\exp(-3J)
$$
by (1) and $WVH\le N/(200P)<M$. The denominator factor obeys
$$
 (W-1)\log v_{r,v}
 \le W\bigl(Rb_0 H+Va_0HP\bigr)
 \le\frac{a_0+b_0}{200}N \le0.077J .
$$

At the sample points $0\le\binom ni\le d^K$. Indeed this is immediate
for $i=0$ and for $i>n$. For $1\le i\le n$, use
$\binom ni\le(en/i)^i\le(e(MA+K)/K)^K$, since the map
$s\mapsto s\log(e(MA+K)/s)$ increases up to $K$.
We have $VP\le R$ and $A/K\le2.46/J_0$, so $e(MA+K)/K\le d$.
Consequently the factor preceding $\exp(x+\delta)$ is bounded by
$$
 \exp(0.077J+KL)\le\exp(0.877J)\le\exp(J)
$$
using $K=4J/(5h)$.

Replace $\exp(x+\delta)$ by $\sum_{m=0}^{J-1}x^m/m!$ to get a matrix $B$.
By [taylor85](Taylor85.lean) the approximating factor is at most
$\exp(0.07J)$ and the error is bounded by $\exp(-1.55J)$.
Thus $B$ has entries bounded in absolute value by $\exp(1.07J)$ and
the error matrix $C$ has entries bounded by $\exp(-0.55J)$.

After dividing each column by $v_{r,v}^{W-1}$, the rows of $B$ evaluate
polynomials in $z$ of degree at most $K+J-2$ at the same $N$ points.
The rescaling preserves rank, so
$$
 \operatorname{rank} B\le K+J-1\le (1/W+1/4)N<0.27N .
$$

## 4. Contradiction

Expand $\Delta=\det(B+C)$ by multilinearity in the rows. A nonzero
term uses at most $0.27N$ rows from $B$ and at least $0.73N$ from $C$.
The Leibniz estimate gives
$$
 \log|\Delta|
 \le N\log2+\log(N!)
      +(0.27\cdot1.07-0.73\cdot0.55)NJ
 \le N(1+\log N)-0.1126NJ<0.
$$
For the last inequality, $1+\log N\le0.1J$ because $J=N/4$ and
$N>10^6$. This contradicts the nonvanishing of the integer determinant
and proves the assertion.

