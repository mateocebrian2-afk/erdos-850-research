# An elementary determinant for the remaining three logarithms

This is a proof on paper, with parts checked in Lean as indicated below.
All logarithms are natural. We use interpolation and integer divisibility,
with no external lower bound for linear forms in logarithms.

## 1. Statement

Let $p$ be prime, $P=\log p$ and $L=\log d$. Suppose that $d,M,E,T$
are positive integers satisfying

$$
 P>3\cdot10^7,\quad 45.97<L<0.83P,\quad 0.99d\le M\le d,
 \quad E\log2\le dP,\quad T\le (L+4)^2P .
$$

We prove that the following gap is impossible.

$$
 0<\Lambda=MP-E\log 2-T\log 3<\exp(-0.3dP). \tag{1}
$$

Assume (1). By [the two-logarithm argument](TWO85.md), there is no
integer relation
$$
 \alpha E+\beta T=\gamma M,\quad
 0<\max(|\alpha|,|\beta|)\le1000 L . \tag{2}
$$
This includes allowing one of $\alpha,\beta$ to vanish.
Also $g=\gcd(M,E,T)\le3$. Indeed, if $g\ge4$ then
$$
 1\le p^{M/g}-2^{E/g}3^{T/g}
   =p^{M/g}(1-e^{-\Lambda/g})
   \le e^{dP/4}\Lambda/g<1 .
$$

## 2. Dimensions

Set
$$
 h=\lceil L\rceil,\quad K=\lceil 200000000 h^5P\rceil,\quad
 I=\left\lceil\frac{K}{300h}\right\rceil,\quad V=100000h^2,
 \quad W=4h^2,\quad J=hK,\quad N=W K(K+1)/2 .
$$
We record the numerical margins explicitly.

* $h\ge46$, $h\le L+1<P$, $K\le200000001h^5 P$ and
  $K/(300h)\le I\le1.001K/(300h)$.
* $J<0.03dP$. In fact $200000001(L+1)^6 e^{-L}<0.03$
  at $45.97$ and decreases thereafter. One may use
  $e^{45.97}>9\cdot10^{19}$, obtained from
  $e>2.71828$ and $e^{0.97}>2.63$.
* $3V<M$ and $K<p$. For the first compare $300000(L+1)^2$
  to $0.99e^L$ as above. For field reductions it suffices to note
  $dP^{30}<p$, since $30\log P<0.17P$ for $P\ge3\cdot10^7$.
  Here $K<P^8$, $I<K$, $2I^2<p$ and $2WV<P^5$.
  We have $E+T<2dP$ by (1) and $\log 2>1/2$.
* $\log N+1<0.1J$, since $N<P^{20}$ and $J>P$.

For a triple of nonnegative integers $(r,s,v)$ write
$$
 X=Mr+Ev,\qquad Y=Ms+Tv,\qquad Z=2^r3^s p^v .
$$
We use $0\le r,s<2I$ and $0\le v<2WV$. Then
$$
 X+Y<4dI+4WVdP<dK/4<p.
 \tag{3}
$$
For the middle inequality divide by $dK$ and bound the two terms by
$4.004/(300h)$ and $0.008/h$.

## 3. Interpolation modulo the original prime

In $\mathbb F_p^2$, take the set
$$
 G=\{(Mr+Ev,Ms+Tv):0\le r,s<I,\ 0\le v<V\}.
$$
It has $I^2 V>K^2$ points. Indeed equality of two images is equality
over the integers by (3). It forces $M/g\mid v-v'$, hence $v=v'$
by $3V<M$, and then $r=r',s=s'$.

**Claim.** No nonzero polynomial of total degree less than $K$ over
$\mathbb F_p$ vanishes on $G+G$.

Suppose $f$ does. All the polynomials $f(\,\cdot+z)$ for $z\in G$
vanish on $G$. They have a common irreducible factor $F$ over
$\mathbb F_p$. Otherwise take a linear combination of the translates
coprime to $f$. For each irreducible factor of $f$, the combinations
divisible by that factor form a proper linear subspace of the coefficient
space. There are fewer than $K<p$ such subspaces, so they cannot cover
that space. The resulting two coprime polynomials would have more
than $K^2$ common zeros, which is impossible.

Here is an elementary dimension proof of the last assertion. For
coprime polynomials of degrees $a,b$, the space of polynomials of total
degree at most $D$ modulo the sum of their two spaces of multiples of
degree at most $D$ has dimension
$$
 \binom{D+2}2-\binom{D-a+2}2-\binom{D-b+2}2+
 \binom{D-a-b+2}2=ab
$$
for $D\ge a+b$. The intersection consists of multiples of the product
by unique factorization. Evaluation on the distinct common zeros in $G$
factors through this quotient and is onto for $D\ge |G|-1$. For each
point take a product of linear factors, one separating it from each
other point, and normalize its value to 1.

Every translate $F(\,\cdot-z)$ for $z\in G$ divides $f$. There are at
most $K$ distinct translates, since associates have the same highest
homogeneous part and hence are equal. The translation stabilizer of $F$
is a proper linear subspace of $\mathbb F_p^2$. It is additive, the field
is prime, and invariance under the entire plane would force $F$ constant
by interpolation in each variable of degree less than $p$. One coset
therefore puts at least $|G|/K$ points of $G$ on an affine line.

Write $\rho=K/I\le300h$. One level $v$ contributes at least
$I/\rho>2$ points. Within this level choose a primitive integer normal
$(u_1,u_2)$ perpendicular to the difference of two of their $(r,s)$
pairs. Its height $B=\max(|u_1|,|u_2|)$ is between 1 and $I-1$.
Since $p\nmid M$, this normal defines the direction of the same line
modulo $p$. Within any one level all differences obey
$u_1\Delta r+u_2\Delta s=0$ over the integers, as $2I^2<p$.
Consequently each occupied level contributes at most $1+(I-1)/B\le2I/B$
points, by primitivity. In particular $B\le2\rho$.

There are at least $VB/(2\rho)$ occupied levels. This is greater than
3, so two such levels have positive difference
$\nu\le3\rho/B$ by averaging their consecutive gaps. Subtract their
line equations to obtain
$$
 M(u_1\Delta r+u_2\Delta s)+\nu(u_1E+u_2T)\equiv0\pmod p.
$$
The absolute value on the left is at most
$2d I B+3\rho(E+T)<p$ by section 2. Thus this is equality over the
integers. It contradicts (2) with $\alpha=\nu u_1$, $\beta=\nu u_2$,
since $\nu B\le 3\rho\le900h<1000L$. This proves the claim.

## 4. The determinant is nonzero

Put $D_0=K(K+1)/2$. The polynomials
$\binom Xi\binom Yj$ for $i,j\ge0$, $i+j<K$ are a basis of the
polynomials of total degree less than $K$ modulo $p$ by triangularity,
since $K<p$. By the claim choose $D_0$ points in $G+G$ on which
the evaluation matrix is invertible. Choose one representative triple
for each with $r,s<2I$, $v<2V$. Use $W$ blocks of these triples,
adding $2Vb'$ to $v$ for block $0\le b'<W$. Translation preserves the
evaluation property because polynomial translation is invertible.

Form the square integer matrix with these $N$ columns and rows indexed by
$i+j<K$, $0\le l<W$, with entries
$$
 C_{i,j,l;r,s,v}=\binom Xi\binom Yj Z^l .
$$
Each term in the determinant has an explicit factor $p^{\sum lv}$.
The minimum of this sum over permutations assigns the smallest block
of $v$ to the largest $l$, then the next smallest block to the next
largest $l$, and so on. Indeed interchanging a pair with both indices
strictly increasing lowers the sum. The blocks have separated levels
and equal sizes, so the minimizing assignment to blocks is unique.

Divide out this minimum power and reduce modulo $p$. All other
assignments vanish. Up to a common sign the surviving terms sum to
the product of the $W$ block determinants, times one unit factor
$(2^r3^s)^l$ for each column. Thus $|\det C|\ge1$. This argument
does not require the separate binomial entries to be units.

## 5. The same determinant is too small

For the row and column in question put
$$
 x=l(X\log 2+Y\log 3)/M,\qquad \delta=lv\Lambda/M.
$$
Then $Z^l=e^{x+\delta}$. We have
$$
 0\le x\le W(3.6 I+2WV P)<0.07J,\qquad
 0\le\delta<e^{-3J}.
$$
Indeed $X\log 2+Y\log 3\le M(2I\log6+vP)$ by (1). After
division by $J$ the contributions are at most $14.4\cdot1.001/300$
and $0.016$. For the perturbation use $2W^2V<M$
from $3200000(L+1)^6<0.99 e^L$ and $J<0.03dP$.

Write $B=\binom Xi\binom Yj$. We have $0\le B\le d^K\le e^J$.
Indeed $B\le\binom{X+Y}{i+j}$, and for $m=i+j>0$ the last
quantity is at most $(edK/(4m))^m$ by (3) and $m!\ge(m/e)^m$.
This bound increases up to $K$ on the range considered.

Replace $C$ by the matrix $A$ with entries
$B\sum_{n=0}^{J-1}x^n/n!$. The [Taylor estimate](Taylor85.lean) gives
$$
 |A_{ij}|\le e^{1.07J},\qquad |(C-A)_{ij}|\le e^{-0.55J}
$$
where the subscripts here denote arbitrary row and column indices.
Each row of $A$ is the evaluation of a real polynomial in $X,Y$
of total degree less than $J+K$. Their span therefore has dimension at
most
$$
 \frac{(J+K)(J+K+1)}2\le0.27N ,
$$
since $J=hK$, $W=4h^2$, and $(h+1)^2/(4h^2)<0.27$.

By [lowRank85](Rank85.lean), $|\det C|<1$. Explicitly, in the
multilinear expansion in the rows of $A$ and $C-A$, a nonzero term
uses at most $0.27N$ rows of $A$. Each product in that term is bounded
by $\exp((0.27\cdot1.07-0.73\cdot0.55)NJ)\le e^{-0.11NJ}$.
The factor $2^N N!$ cannot compensate since $\log N+1<0.1J$.
This contradicts section 4 and proves the assertion.
