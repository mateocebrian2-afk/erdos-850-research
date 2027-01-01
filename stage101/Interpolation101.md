# A uniform bound by 2-adic interpolation

**Proposition.** Let $A,B,b,c,d,u,v$ be positive integers. Suppose $A,B>1$,
$b$ is odd, $B\equiv1\pmod4$, and
$$
 A+1=2^vB^c,\qquad B^d=1+2^uA^b.
$$
Then $d<2^{36}$. This argument works for every odd $b$ and uses only the
endpoints. The arithmetic reduction is formalized in [LongLift101](LongLift101.lean).
The determinant estimate below is a written proof.

## From the endpoints to a long congruence

Suppose $n=\lfloor\log_2 d\rfloor\ge36$. Since $B^d>A^b\ge A\ge B^c$,
we have $d>c$. Reducing the second equation modulo $B^c$ gives
$B^c\mid 2^u-1$. Write $s=\nu_2(B-1)$ and $e=\nu_2(d)$. Factoring off
the odd exponent and then repeatedly using differences of squares gives
$u=s+e$, since $A$ is odd and $B^j+1\equiv2\pmod4$. The cofactor
$(2^u-1)/B$ is $-1\bmod 2^s$. Thus $2^u-1\ge(2^s+1)(2^s-1)$, so
$e\ge s\ge2$ and $u\le2n$. This is the bound in
[Even100](../stage100/Even100.lean).

Take any prime $p\mid(B+1)/2$. It is odd, and $d$ is even, so $p\mid A$.
We have
$$
 b\le \nu_p(B^d-1)=\nu_p(B+1)+\nu_p(d).
$$
Indeed, start with $-B\equiv1\pmod p$ and raise to the prime factors of
$d$ in succession. By the binomial theorem the valuation of the difference
from $1$ increases by one at a factor $p$ and stays unchanged otherwise.
Thus $3^b\le (B+1)d\le d^3$, implying $b<2n+2$ since $9>8$.

Put $M=u+v$ and $H=1-2^u$. As $A<2^M$ and $2^d\le B^d-1=2^uA^b$,
$$
 M>\frac{d-u}{b}\ge\frac{2^n-2n}{2n+2}\ge256n^4.
$$
Here $2^n\ge1024n^5$ holds at $36$ and follows by induction since
$(37/36)^5<2$. Since $A\equiv-1\pmod{2^v}$ and $b$ is odd, we get
$$
 B^d\equiv H\pmod{2^M}.
$$

## A 2-adic estimate independent of the endpoint equations

The precise statement of [`interpolation101`](LongLift101.lean) is the
following. Let $n\ge36$, $2^n\le d<2^{n+1}$, $2\le u\le2n$,
$1<B<2^u$ and $B\equiv1\pmod4$. Then
$$
 2^{256n^4}\nmid B^d+2^u-1.
$$
Assume this divisibility for a contradiction. In the rest of the proof
take $M=256n^4$ and $H=1-2^u$, so $B^d\equiv H\pmod{2^M}$.
The preceding reduction shows that the endpoint equations would imply
this divisibility for $d\ge2^{36}$.

## A nonzero integer determinant

Choose
$$
 K=64n^3,\quad L=2n,\quad N=KL=128n^4,\quad R=S=12n^2.
$$
In particular $2N\le M$, $R\le d$ and $(R-L+1)S\ge N$. Form a matrix over
the integers with $RS$ rows and $N$ columns. Row $(r,w)$, for
$0\le r<R$, $0\le w<S$, corresponds to
$$
 x=r+dw,\qquad y=B^r H^w.
$$
Its entry in column $(j,\ell)$ is $x^j y^\ell$ for $0\le j<K$,
$0\le\ell<L$, with zeroth powers equal to $1$.

The columns are independent over $\mathbb Q$. Otherwise a nonzero
$F(X,Y)=\sum_{\ell\in I} f_\ell(X)Y^\ell$ vanishes on the grid, where
$I\subseteq\{0,\ldots,L-1\}$, $t=|I|>0$, and each $f_\ell$ is nonzero
of degree less than $K$. For $r\le R-t$, all $t$ points
$(x+i,B^i y)$, $0\le i<t$, occur. The vector $(y^\ell)_{\ell\in I}$
is nonzero and annihilated by the matrix defining
$$
 P(X)=\det\big[B^{i\ell} f_\ell(X+i)\big]_{0\le i<t,\ \ell\in I}
$$
at $X=x$. The coefficient of degree $\sum_{\ell\in I}\deg f_\ell$
is the product of the leading coefficients times the nonzero Vandermonde
determinant on the distinct $B^\ell$. Hence $P$ is nonzero of degree
at most $t(K-1)<N$. But it has $(R-t+1)S\ge N$ distinct roots since
$R\le d$, a contradiction. Fix any nonzero $N$-row minor $D$.

## Incompatible bounds

For each column the congruence gives $y^\ell\equiv(B^\ell)^x\pmod{2^M}$.
As $4\mid B^\ell-1$, the column is a sum of the vectors with entries
$$
 (B^\ell-1)^h x^j \binom{x}{h}\quad(0\le h<N)
$$
and an error vector divisible entrywise by $2^{2N}$. Expand $D$ by
multilinearity. A term with a chosen polynomial column has a factor
$2^{2h}$ from that column, and the remaining vector is integral and
comes from a polynomial of degree at most $j+h$. Assign $h=N$ to an
error column, which contributes $2^{2N}$.

In a nonzero term the assigned numbers $j+h$ in increasing order must
be at least $0,1,\ldots,N-1$ respectively. Otherwise some $i$ columns
would be evaluations of polynomials of degree at most $i-2$, a space
of dimension at most $i-1$. An error column cannot occur among these
since it has $j+h\ge N$. Consequently
$$
 \nu_2(D)\ge 2\binom N2-2L\binom K2=NK(L-1).
$$

On the other hand $x<dS<2^{3n/2}$ since $2S\le2^{n/2}$ by the same
bound $2^n\ge1024n^5$. Also $B,|H|<2^{2n}$ and $|y|<2^{4nR}$.
Bounding each of the $N!$ products in the determinant and using $N<2^n$
gives
$$
 \frac{\log_2|D|}{N}
 \le n+\frac{3n(K-1)}4+2nR(L-1)
 <n+96n^4<K(L-1).
$$
This contradicts $|D|\ge 2^{\nu_2(D)}$ and proves the proposition.
