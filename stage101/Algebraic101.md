# A finite algebraic proof for the unit case

**Proposition.** Let $A,B>1$ and $b,c,d,u,v$ be positive integers, with
$b$ odd and $B\equiv1\pmod4$. Suppose
$$
 A+1=2^v B^c,\qquad B^d=2^u A^b+1.
$$
Then $d<2^{22}$ and $u\le42$. If also $\gcd(c,d)=1$ and
$$
 g=\gcd(|u+1-b|,|(v+1)d-c|)\ge8,
$$
there is no solution.

The height bound uses a rectangular grid and a determinant over the integers.
Its upper estimate uses a finite binomial expansion and ordinary absolute
values. All fractional powers below are positive real roots, so the proof
needs no estimate for linear forms in logarithms or classification of
perfect powers. This is a mathematical proof with a separate
[finite Python check](AlgebraicCheck101.py). The determinant argument
has not been formalized in Lean.

## 1. Endpoint estimates

The integer $A$ is odd. Since $A\ge B^c$, we have $d>bc$. Reducing the
second equation modulo $B^c$ gives $B^c\mid2^u-1$. Write
$s=\nu_2(B-1)$ and $e=\nu_2(d)$. Factoring off the odd part of $d$ and
then repeatedly using differences of squares gives $u=s+e$, since
$B^j+1\equiv2\pmod4$. The cofactor $(2^u-1)/B$ is $-1\bmod 2^s$.
Thus $2^u-1\ge(2^s+1)(2^s-1)$, whence $e\ge s\ge2$.
These estimates also occur in [Even100](../stage100/Even100.lean).

Suppose for contradiction that $2^n\le d<2^{n+1}$ with $n\ge22$.
Then $u\le 2n$, $c\le n$, and the least integer $h$ with $B<2^h$
satisfies $3\le h\le2n$.

Take a prime $p\mid (B+1)/2$. It is odd. Since $d$ is even, $p\mid A$.
We have
$$
 b\le\nu_p(B^d-1)=\nu_p(B+1)+\nu_p(d).
$$
Indeed, successively raise $-B\equiv1\bmod p$ to the prime factors
of $d$, counted with multiplicity. For an exponent prime to $p$, the
geometric cofactor is a unit modulo $p$. At exponent $p$, the binomial
expansion of $(1+w)^p-1$ for $p\mid w$ has first term $pw$ and all
other terms have strictly higher valuation. Hence
$3^b\le(B+1)d<2^{h+n+1}$. Since $3^{12}>2^{19}$,
$$
 \frac{bh}{h-1}
 <\frac{12}{19}\frac{h(h+n+1)}{h-1}
 \le\frac{36}{19}(n+1)\le 2n.
$$
For the middle inequality, the convex quadratic
$h^2-(2n+2)h+3n+3$ is nonpositive at both $3$ and $2n$.

Set
$$
 k=d-bc,\quad N=u+vb,\quad M=64n^2h,\quad
 \delta=1-\frac{B^k}{2^N}
       =1-\frac{A^b+2^{-u}}{(A+1)^b}.
$$
Here $k\ge d-2n^2>8n^2$.
The inequality $2^n\ge385n^3$ holds at $22$ and follows by induction
since $(23/22)^3<2$. Thus
$$
 (h-1)d\ge\frac{385}{128}Mb=(3+1/128)Mb.
$$
Since $M/128\ge3n^2/2>3n+1$ and $u\le2n$,
$$
 A^b=\frac{B^d-1}{2^u}>2^{(h-1)d-u-1}>2^{(3M+n)b}.
$$
In particular, by the elementary inequality $1-z^b\le b(1-z)$ for
$0\le z\le1$,
$$
 0<\delta\le\frac b{A+1}<2^{-3M}.
$$
We will also use $N\le kh$, since $2^{N-1}<B^k<2^{kh}$.

## 2. A nonzero integer minor

Put $S=n$, $R=64nh$, $I=8nh+n$ and $J=8n$. Thus $RS=M$ and
$(I-S+1)J\ge M$. Use rows indexed by $0\le i<I$, $0\le j<J$, with
$$
 \lambda=ki+Nj,\qquad \beta=2^i B^j .
$$
The integers $\lambda$ are distinct. A collision would give
$ki'=Nj'$ for some $0<i'<I$, $0<j'<J$. But then
$$
 2^{-i'}\le1-\frac{B^{j'}}{2^{i'}}
 =1-(1-\delta)^{j'/k}\le\delta<2^{-3M},
$$
impossible since $j'<k$ and $I<3M$. We have
$$
 0\le\lambda\le H:=kn(16h+1),\qquad H\le\frac{13}{50}kR.
$$

Use the $M$ columns
$$
 \binom{\lambda}{r}\beta^\ell,\qquad 0\le r<R,\quad 0\le\ell<S.
$$
As in the grid argument in [Interpolation101](Interpolation101.md),
a rational dependence would give a relation
$\sum_{\ell\in E} f_\ell(\lambda)\beta^\ell=0$ on every row,
where $t=|E|\ge1$ and each $f_\ell$ is a nonzero polynomial of degree
less than $R$. This follows because the binomial polynomials have distinct
degrees. For $0\le i\le I-t$ and every $j$, the $t$ consecutive
rows starting at $(i,j)$ and increasing $i$ show that
$$
 P(X)=\det\big[2^{w\ell} f_\ell(X+kw)\big]_{0\le w<t,\ \ell\in E}
$$
vanishes at $X=\lambda$, by the null vector $(\beta^\ell)_{\ell\in E}$.
The coefficient of degree $\sum_\ell\deg f_\ell$ is the product of the
leading coefficients times the Vandermonde determinant on the distinct
numbers $2^\ell$. Hence $P$ is nonzero of degree at most $t(R-1)<M$.
This contradicts the $(I-t+1)J\ge M$ distinct roots. Fix an $M$-row
minor with nonzero integer determinant $D$.

## 3. Bounding the minor by a weighted binomial expansion

Let $m=\lfloor n/2\rfloor$. Factor $2^{m\lambda/k}$ out of each row.
The total factor is at most $2^{mMH/k}$. Write
$z_\ell=2^{(\ell-m)/k}-1$. The remaining entries are
$$
 \binom{\lambda}{r}(1+z_\ell)^\lambda
       (1-\delta)^{j\ell/k}
$$
because $\beta=2^{\lambda/k}(1-\delta)^{j/k}$.
Here $0\le j\ell<8n^2<k$. Replacing the last factor by $1$ therefore
introduces an entrywise error of absolute value at most
$\binom Hr(1+|z_\ell|)^H\delta$.

Split each scaled column into its error column and the $H+1$ columns
with entries
$$
 \binom{\lambda}{r}\binom{\lambda}{a}z_\ell^a,\qquad 0\le a\le H .
$$
Assign weight $a$ to such a polynomial column and weight $M$ to an
error column. Put $L=M(M-1)/2$, $P_0=M(R-1)/2$.
In any nonzero term of the multilinear expansion, the sorted values
of $r+$ weight must dominate $0,1,\ldots,M-1$ term by term. Otherwise
some $i$ columns, none of them error columns, come from polynomials of
degree at most $i-2$, a space of dimension smaller than $i$. Thus the
sum of the weights is at least $L-P_0$, since $\sum_{r,\ell} r=P_0$.

For each column, the sum of the entrywise maximum bounds multiplied
by $8^{\text{weight}}$ is at most
$$
 \binom Hr\left((1+8|z_\ell|)^H+
                  8^M\delta(1+|z_\ell|)^H\right)
 \le 2\binom Hr(1+8|z_\ell|)^H.
$$
Applying the Leibniz bound to each determinant, inserting these weights,
and then summing over all choices of columns gives
$$
 |D|\le
 M!\,2^M\,8^{-L}
 \left(8^{P_0}\prod_{r<R}\binom Hr^n\right)
 \left(2^{mMH/k}\prod_{\ell<n}(1+8|z_\ell|)^{HR}\right).
 \tag{1}
$$

For the first parenthesis, $r!\ge(r/3)^r$ for $r\ge1$ by induction,
using $(1+1/r)^r\le3$ from the binomial theorem and
$j!\ge2^{j-1}$ for $j\ge1$. The arithmetic-geometric mean inequality
with weights $r$ on $R/r$, $1\le r<R$, gives
$\prod_{r=1}^{R-1}(R/r)^r\le2^{R(R-1)/2}$.
It follows that
$$
 8^{P_0}\prod_{r<R}\binom Hr^n
 \le (48H/R)^{P_0}\le (16k)^{P_0}
 \le 2^{(n+5)P_0}\le 2^{5M^2/8},
$$
where $k<2^{n+1}$, $P_0\le M^2/(2n)$ and $n\ge22$.

For the second parenthesis let $w=|\ell-m|$. As $8w\le k$, apply
arithmetic-geometric mean to $8w$ copies of $2^{1/8}$ and $k-8w$
copies of $1$. Since $2^{1/8}<35/32$,
$$
 |z_\ell|\le 2^{w/k}-1\le 3w/(4k).
$$
Hence
$$
 (1+8|z_\ell|)^k\le(1+6w/k)^k
 \le (1+1/k)^{6wk}\le 3^{6w}\le2^{10w}.
$$
Using $\sum_{\ell<n}|\ell-m|\le n^2/4$, $m\le n/2$ and $Rn=M$ gives
$$
 2^{mMH/k}\prod_{\ell<n}(1+8|z_\ell|)^{HR}
 \le 2^{3MnH/k}\le 2^{39M^2/50}.
$$
Finally $M!\le2^{M^2/32}$ since $M\ge1024$ and $M\le2^{M/32}$
in this range (induct using $(1+1/1024)^{32}<2$). Formula (1) yields
$$
 |D|\le 2^{M^2/32+M-3L+5M^2/8+39M^2/50}
       =2^{-51M^2/800+5M/2}<1.
$$
This contradicts $D\in\mathbb Z\setminus\{0\}$. Thus $d<2^{22}$,
and $u\le2\nu_2(d)\le42$.

## 4. Checking the remaining exponents

Now assume $\gcd(c,d)=1$ and $g\ge8$. Since $d$ is even, $c$ is odd.
Write $T=B^c$. Then $\nu_2(T-1)=s$, by the odd geometric cofactor.
The [standalone certificate](AlgebraicCheck101.py) enumerates every
divisor $T>1$, $T\equiv1\bmod4$, of $2^u-1$ for $2\le u\le42$
by trial division up to the square root, including the complementary
divisors. This gives 688 pairs $(T,u)$. It puts $D_0=2^{u-s}\mid d$.

For each of $p=3,5,17,257,65537$, the condition $T^{D_0}\equiv1\bmod p$
implies $B^{D_0}\equiv1\bmod p$, since $c$ is odd and $p-1$ is a power
of two. Thus $p\mid A$ and $2^v T\equiv1\bmod p$. As $2^{32}\equiv1$
for each of these primes, testing $v$ modulo 32 suffices. The nine
remaining pairs have $u\in\{4,8,16,32\}$. If $b=1$ the odd integer $g$
divides $u$, contradicting $g\ge8$.

For $b\ge3$ each of the nine has $3\mid B^{D_0}-1$ and
$27\nmid T^{D_0}-1$, so $27\nmid B^{D_0}-1$. But $3\mid A$ gives
$27\mid B^d-1$. The geometric cofactor is therefore divisible by 3
and congruent to $d/D_0$ modulo 3, forcing $3D_0\mid d$. For $q=7,13$,
we have $q-1\mid3D_0$, so $q\nmid T$ implies $2^v T\equiv1\bmod q$.
The certificate checks all lifts of the earlier residues to modulus
96, since $2^{96}\equiv1\bmod q$. For each pair one of these two primes
excludes all lifts. This finishes the proof.

Run `python3 stage101/AlgebraicCheck101.py` from the repository root.
The check uses no factorization files and no bound on $b,c,d,v$.

