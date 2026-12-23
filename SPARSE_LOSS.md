# A power bound on the exponent ratio in the loss equation

Mateo Cebrián Fraile · 23 December 2026 · Erdős #850 · Proposed proof for independent review

## 1. Statement

Let $X,Y>1$ be odd integers and $a,d,r,v$ positive integers with
$$
d>2a,\qquad v>2r,\qquad \gcd(a,d)=\gcd(r,v)=1.
$$
Write $M=\max(d,v)$. We propose that every solution of
$$
2X^{d+a}-X^aY^v-2Y^r+1=0 \tag{1}
$$
with sufficiently large $M$ satisfies
$$
\boxed{a/d<M^{-1/100}.} \tag{2}
$$
In particular, for any fixed $C_0$ there are only finitely many solutions with $d\le C_0a$. The exponent is chosen for room in the estimates. No numerical threshold is asserted.

**Application.** Take the case of matched triples where $x\mid y$, $x+2\mid y+2$, the multiplier $(y-x)/\operatorname{lcm}(x,x+2)$ is odd with two distinct prime factors and $x+1\nmid y+1$. Use the analytic reduction summarized in [PR 28, Sections 1 and 3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/043b685fe4c709f3ca3fe27b147f1f892c210195/PAIRED_ROOTS.md). With **reduced** exponents,
$$
X=A^2,\quad Y=B^2,\quad d=T/2-a,\quad r=R/2,\quad v=b+R.
$$
The coprimalities follow from $\gcd(T,a)=\gcd(R,b)=1$. The prime underlying $A$ has exponent ratio in the two centers
$$
\frac{\nu_p(y+1)}{\nu_p(x+1)}=1+T/a=3+2d/a.
$$
Thus any infinite sequence of distinct matches in this family must have this ratio tending to infinity. In particular it is $\gg W^{1/200}$ since $W=(TR+aR+3bT)/\gcd(T,R)\ll M^2$. The proof uses no finite exclusions. Section 8 also derives a count of $o((\log H)^2)$ pairs with $x+1\le H$ using PR 27. The argument leaves the range of small $a/d$ and the general problem open.

## 2. Heights and notation

All logarithms are natural. Put
$$
\alpha=a/d,\quad \gamma=r/v,\quad L=v\log Y,\quad V=Y^v,\quad
\delta=2X^d/Y^v-1=(2Y^r-1)/(X^aY^v).
$$
We have $0<\delta<2e^{-L/2}$ and $d\log X=L-\log 2+\log(1+\delta)$. In particular $L\gg M$.

We use Matveev's estimate as stated in [Luca and Oyono, INTEGERS 13 (2013), A33, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3). For at most three positive algebraic numbers $u_i$ in a real field of degree $D$, integral exponents of absolute value at most $B\ge 2$ and $\Lambda=\prod u_i^{b_i}-1\ne0$, it gives
$$
-\log|\Lambda|\ll D^2(1+\log D)\log B\prod_i\max(Dh(u_i),|\log u_i|,0.16),
$$
where $h$ denotes absolute logarithmic height. Omit zero exponents and unit bases equal to 1. Applied to $\delta$ with bases $2,X,Y$, this yields
$$
 L\ll (\log X)(\log Y)\log M,\qquad L\gg dv/\log M. \tag{3}
$$

Assume for contradiction that (1) holds for arbitrarily large $M$ with
$$
 S=M^{1/100},\qquad \alpha\ge 1/S,\qquad \tau=M^{-1/2}=S^{-50}.
$$
All estimates below are uniform as $M$ tends to infinity under this assumption.

## 3. A height lemma allowing changes of scale

For this section only, let $1\le c\le n/2$, $m\ge1$, $0\le q\le m/2$ be integers. For positive integral coefficients with $\nu_2(C)=1$, $D,F$ odd and $E$ even, put $H=\log\max(3,C,D,E,F)$ and $N=\max(2,n,m)$. A positive integral point $(U,Z)$ of
$$
 f(U,Z)=CU^{n+c}-DU^cZ^m-EZ^q+F=0
$$
satisfies
$$
 \log Z\ll N^6(H+\log N). \tag{4}
$$
Here and below we use the expansion from PR 28 with the coefficients retained. We give details to track uniformity.

Give $U,Z$ weights $m/n,1$. The binomial in the top form $U^c(CU^n-DZ^m)$ is irreducible by Eisenstein at 2 in the variable $Z$ over $\mathbb Z[U]$ after removing any numerical content. A nontrivial factorization over $\mathbb Q$ would therefore have a factor with top form a constant times $U^j$, $j>0$. Its leading coefficient in $U$ is constant. After scaling $U=Z^{m/n}u$ and dividing by $Z^{jm/n}$ its limit is a multiple of $u^j$. All its roots satisfy $U=o(Z^{m/n})$ as $Z\to+\infty$, hence $|U|^c=O(Z^{q-m})$ by the equation. Its constant coefficient must then be a polynomial tending to zero, impossible since $F-EZ^q$ is not identically zero, even for $q=0$. This also proves irreducibility over $\mathbb Q(Z)$ by primitivity.

Write $\xi=(DZ^m/C)^{1/n}$, $u=(EZ^q-F)/(DZ^m\xi^c)$. The branch near $\xi$ is given by $U=\xi(1+w)^{1/n}$ with $w(1+w)^{c/n}=u$. For $0\le j<n+c$, Lagrange inversion gives
$$
 U^j=\xi^j\sum_{k\ge0}c_{jk}u^k,\qquad
 c_{j0}=1,\qquad c_{jk}=\frac j{nk}\binom{(j-ck)/n-1}{k-1}\quad(k\ge1).
$$
We have $|c_{jk}|\le 2^{3k+1}$ by bounding the absolute binomial by $\binom{3k}{k-1}$. Also $n^{2k}c_{jk}$ is integral. At primes dividing $n$, use the denominator $n^k k!$ and $\nu_p(k!)\le k$. At other primes put $s=(j-ck)/n$ and use $\binom{s}{k}+(c/n)\binom{s-1}{k-1}$, integral there by approximation of the upper arguments by nonnegative integers. The series converges for sufficiently small $|u|$ by the coefficient bound.

**Identifying the integral branch.** If $U$ is integral and $\log Z$ exceeds a sufficiently large multiple of $N^6(H+\log N)$, then $|(U/\xi)^n-1|\le (EZ^q+F)/(DZ^m)\ll e^H Z^{-m/2}$ since $U\ge1$. Thus it is on the indicated branch, including when $q=0$ and $E<F$. Here the inverse is uniform near zero because $0<c/n\le1/2$ and the derivative of $w(1+w)^{c/n}$ stays bounded away from zero for real $|w|\le1/4$.

Set $P=10N^2$. Take $U^j Z^\ell$ for $0\le j<n+c$, $0\le\ell\le P-jm/n$. Their number is at least $(n+c)(P+1-2m)>n(P+1)$. Expand and reduce $\xi^n=DZ^m/C$. Collect terms in positions $(\rho,b)$ representing $\xi^\rho Z^b$, with $0\le\rho<n$, $b$ any integer. The weight $\rho m/n+b$ at index $k$ is at most $P-k(m+cm/n-q)\le P-k/2$. Cancel each position of nonnegative weight separately. There are at most $n(P+1)$ equations, using only $k\le2P$.

For clarity, if $j-ck=hn+\rho$, the coefficient before expanding $(EZ^q-F)^k$ is $c_{jk}D^{-k}(D/C)^h$ and the remaining power of $Z$ is $\ell-mk+mh$. Since $|h|\le k+2$, multiplying by $(CDn^2)^{10P+10}$ clears all denominators and the entries then have log size $O(P(H+\log N))$. Taking a maximal independent set of columns and one more column, the signed maximal minors on independent rows give a nonzero integral kernel vector (use a unit vector at rank zero). The determinant bound gives an auxiliary polynomial $G$ of log coefficient size $O(N^5(H+\log N))$.

The surviving weights through $2P$ are at most $-1/n$. At $k=2P+1+i$ they are at most $-(1+i)/2$. The absolute coefficient sum per input and index, including $(D/C)^{\rho/n}$, is at most $\exp(O((k+1)(H+\log N)))$. Summing the geometric majorant gives
$$
 |G(U,Z)|\le \exp(O(N^5(H+\log N)))Z^{-1/n}<1
$$
for the assumed large $\log Z$. Therefore $G(U,Z)=0$. But $\operatorname{Res}_U(f,G)$ is nonzero since $\deg_U G<n+c$. Its coefficient 1-norm has logarithm $O(N^6(H+\log N))$ by the Sylvester determinant with at most $P$ rows of $f$ and $n+c$ rows of $G$. The root bound for a nonzero integer polynomial proves (4). In particular (1) has finitely many solutions for bounded $M$ by taking $(C,D,E,F)=(2,1,2,1)$, then bounding $X$ by $Y^v$.

## 4. Two independent approximations would compress both degrees

For any fixed $C_*>0$, the integer triples $(I,J,K)$ satisfying
$$
 \max(|I|,|J|,|K|)\le C_* S^2,\qquad
 |I\alpha+J\gamma+K|\le\tau \tag{5}
$$
span a space of dimension at most one over $\mathbb Q$ for sufficiently large $M$.

Indeed, two independent such rows have nonzero determinant on the first two columns. Otherwise eliminating those columns gives a nonzero integer of size $O(S^2\tau)$, and a row supported on the last column alone must be zero. Solving both exact linear equations by Cramer's rule gives reduced fractions $c/n,q/m$ with
$$
 n,m\ll S^4,\qquad
 |\alpha-c/n|+|\gamma-q/m|\ll S^2\tau.
$$
By denominator separation at $0,1/2$ and $\alpha\ge1/S$, we have $0<c/n\le1/2$ and $0\le q/m\le1/2$.

Put $u=\lfloor d/n\rfloor$, $w=\lfloor v/m\rfloor$. If $\alpha=c/n$ then $n\mid d$, $a=cu$. Otherwise $1/(dn)\le|\alpha-c/n|$ gives $1/d\ll S^6\tau$, so $d\ge n$ and
$$
 |d-nu|+|a-cu|\ll S^4+dS^2\tau\ll dS^{10}\tau.
$$
The same argument for $v,r$ gives $v\ge m$ and $|v-mw|+|r-qw|\ll vS^{10}\tau$. This includes $q=0$.

Set $U=X^u,Z=Y^w$. Write (1) with these variables as in Section 3, initially with coefficients
$$
 2X^{d+a-(n+c)u},\quad X^{a-cu}Y^{v-mw},\quad 2Y^{r-qw},\quad 1.
$$
Clear all negative powers by multiplying through by the same odd integer. The parities required in (4) hold and $H\ll1+S^{10}\tau L$. As $w\ge v/(2m)$, (4) gives
$$
 L\le 2m\log Z\ll S^{28}(\log M+S^{10}\tau L)=o(L),
$$
using $L\gg M=S^{100}$. This proves the assertion.

## 5. A polynomial with few exponent differences

Return to (1). Use the expansion of Section 3 with
$$
 \xi=(V/2)^{1/d},\qquad u=(2Y^r-1)/(V\xi^a).
$$
Normalize weights by $v$, so $\xi^\rho Y^b$ has weight $\rho/d+b/v$. Each expansion step costs at least $1+\alpha-\gamma>1/2$ in weight.

Put
$$
 P=\lceil64S\rceil,\quad R_0=\lceil10^5 S^2\rceil,\quad
 n_1=\min(d,R_0),\quad n_2=\min(v,R_0),\quad k_0=2(P+3).
$$
Take the following monomials $X^jY^\ell$.

* For $0\le i<n_1$, take $j$ the least nonnegative residue of $ia$ modulo $d$. When this residue is below $a$, take also the exponent $j+d$.
* Independently take $\ell=(wr\bmod v)+pv$ with $0\le w<n_2$, $0\le p<P$.

Coprimality makes these choices distinct. The number of extra exponents in the first list is $1+\lfloor(n_1-1)\alpha\rfloor$, counting zero and the wraps of the progression. It equals $a$ for $n_1=d$ and is at least $n_1\alpha-1$ otherwise. We therefore have at least
$$
 n_1n_2P(1+1/S-1/R_0)
$$
unknowns, each with $j<d+a$, $\ell<Pv$ and initial weight at most $P+2$.

Cancel separately all positions $(\rho,b)$ of weight at least $-1$. Only $k\le k_0$ can enter. At index $k$, the two residues are
$$
 \rho\equiv(i-k)a\bmod d,\qquad b\equiv(w+s)r\bmod v,\qquad 0\le s\le k,
$$
where $s$ counts copies of $2Y^r$ in the binomial expansion. Hence the numbers of residues are at most $\min(d,n_1+k_0)$ and $\min(v,n_2+k_0)$. For fixed residues there are at most $P+4$ possible weights in $[-1,P+2]$, each specifying one position. The equation count is thus at most
$$
 n_1n_2(1+k_0/R_0)^2(P+4)< n_1n_2P(1+1/S-1/R_0).
$$
For example $k_0\le136S$ and $4/P\le1/(16S)$.

The matrix has $O(S^5)$ columns. The denominator and size estimates in Section 3 with $k_0$ in place of $2P$ give integer entries of log size $O(S\log M)$ after common scaling. As before, minors give a nonzero integer polynomial $G$ with log coefficient size $O(S^6\log M)$. At the point in (1),
$$
 |G(X,Y)|\le \exp(O(S^6\log M)-L)<1,\qquad G(X,Y)=0. \tag{6}
$$
Indeed, the surviving weights through $k_0$ are below $-1$ and those at $k_0+1+i$ are at most $-1-(1+i)/2$. The absolute coefficient sum per monomial at index $k$ is $\exp(O(k+1))$ before multiplying by the coefficient of $G$.

## 6. The largest surviving terms

Collect the **full** series first by the positions $(\rho,b)$, adding rational coefficients and deleting zeros. Any weight bounded below receives only finitely many contributions. There is a nonzero position of weight at least $-2(P+3)$. To see this, fix the exponents and $G$ and let the real variable $Y$ tend to infinity. The $d$ large roots of (1) are obtained by replacing $\xi$ by $\zeta\xi$ with $\zeta^d=1$ in the expansion, including in $u$. Each collected coefficient is multiplied by $\zeta^\rho$. If all the indicated positions vanished, $G$ on every large root would be $O(V^{-2(P+3)})$. The other $a$ roots tend to zero by the scaling in Section 3, so $G=O(V^P)$ there. The product formula for the resultant would make the nonzero polynomial $\operatorname{Res}_X(2X^{d+a}-X^aY^v-2Y^r+1,G)$ tend to zero since $a<d/2$. This is impossible. This argument needs no uniform bound on the implicit constants for the limit with exponents fixed.

Let $H_0$ be the greatest surviving weight. Retain all positions of weight at least $-4(P+3)$. They come from $k\le10(P+4)$, hence there are polynomially many in $S$. The discarded total at the actual point is at most
$$
 \exp(O(S^6\log M)-4(P+3)L)
$$
by the same geometric estimate as in (6). In particular $H_0\ge-2(P+3)$ leaves room to divide by $\exp(H_0L)$.

Represent each retained position once as
$$
 \rho=I'a+p'd,\qquad b=J'r+q'v,\qquad K'=p'+q'
$$
using any contributing term, with $I'=i-k$, $J'=w+s$. All five integers are $O(S^2)$ since $\rho/d\in[0,1)$ and $b/v=O(P+1)$. The triple $(I',J',K')$ determines the position uniquely since $p'$ is determined by $I'$. Its contribution is
$$
 c\,2^{-I'\alpha}\exp((I'\alpha+J'\gamma+K')L),
$$
where $c$ absorbs $2^{-p'}$. All such $c$ are nonzero rationals with a common denominator and scaled numerators of log size $O(S^6\log M)$ by Section 3 and the bound on $k$.

Select the positions of weight at least $H_0-\tau$. All pair differences satisfy (5) with an absolute $C_*$. A single position cannot cancel the rest in (6) since $\tau L\gg S^{50}$ dominates the log sizes. Thus there are at least two. Their triples lie on one line by Section 4. Write them as a first triple plus distinct nonnegative integer multiples of a primitive integer vector $(I,J,K)$, choosing the orientation so that
$$
 \lambda=I\alpha+J\gamma+K\le0.
$$
If $\lambda=0$ choose either end first. In either case the first triple has weight $H_0$. The multiples range from zero to $O(S^2)$ and $I,J,K=O(S^2)$.

Divide (6) by the first exponential including its power of 2 and clear the common denominator. With
$$
 z=2^{-I\alpha}e^{\lambda L}
$$
we obtain an integer polynomial $P_1$ of positive degree $O(S^2)$ with nonzero constant coefficient, log coefficient size $O(S^6\log M)$ and
$$
 |P_1(z)|\le e^{-\tau L/2}. \tag{7}
$$
Indeed every unselected retained term loses at least $\tau L$ in its exponential, while all other costs together are $\exp(O(S^6\log M))$. The discarded series is smaller still. This permits $P_1(z)=0$ provisionally.

As $P_1(0)$ is a nonzero integer, (7) gives $z\ge\exp(-O(S^6\log M))$ by summing the positive-degree terms for $z<1$. Consequently
$$
 |\lambda|L\ll S^6\log M. \tag{8}
$$
By factoring $P_1$, some root $\theta$ has distance at most $\exp(-c_1\tau L/S^2)$ from $z$ for an absolute $c_1>0$. Take $\eta=(\theta+\bar\theta)/2$. It is positive for large $M$, and
$$
 D=[\mathbb Q(\eta):\mathbb Q]\ll S^4,\qquad h(\eta)\ll S^6\log M,\qquad
 |\eta/z-1|\le \exp(-c_2\tau L/S^2) \tag{9}
$$
for some $c_2>0$. For the height bound, a root's height is at most the log coefficient 1-norm by the Mahler measure bound, and $h(\eta)\le2h(\theta)+2\log 2$.

## 7. Separating the algebraic approximation

Set $\Delta=Iav+Jrd+Kdv=dv\lambda$. Direct substitution gives
$$
 z^d=2^{-Ia}Y^\Delta,\qquad
 z^v=2^{Jr+Kv}X^\Delta(1+\delta)^{-\Delta/d}.
$$
Use the identity with the larger exponent on the left. Put
$$
 \Lambda=
 \begin{cases}
 \eta^d 2^{Ia}Y^{-\Delta}-1,&d=M,\\
 \eta^v 2^{-(Jr+Kv)}X^{-\Delta}-1,&v=M>d.
 \end{cases}
$$
By (9) and $\delta<2e^{-L/2}$ we have
$$
 |\Lambda|\le \exp(-c_3\tau L/S^2) \tag{10}
$$
for some $c_3>0$. Indeed the exponents and $|\Delta|$ are polynomially bounded in $M$.

**Nonvanishing, including tied weights.** If $d=M$ and $I=0$, a nonzero $\lambda$ has $|\lambda|L\ge L/v\gg M/\log M$ by (3), contradicting (8). If also $\lambda=0$, all selected positions have the same $\rho$ and weight, hence the same $b$, which contradicts distinctness. Thus $I\ne0$. Were $\Lambda=0$, taking field norms and then the 2-adic valuation gives $d\mid IaD$ since $Y$ is odd. This implies $d\mid ID$ by coprimality, impossible since $0<|I|D\ll S^6<M$ for large $M$.

If $v=M>d$, similarly $J=0$ would force $\lambda=0$ by $L/d\gg M/\log M$. Equal weights and equal residues of $b$ modulo $v$ force equality of $\rho$ and $b$ since $0\le\rho/d<1$. Thus $J\ne0$. Vanishing would give $v\mid(Jr+Kv)D$ since $X$ is odd, so $v\mid JD$, again impossible.

Finally apply Matveev to $\Lambda$ with bases $\eta,2$ and either $Y$ or $X$. The last base has log at most $L/M$ in the respective case. We have $|\log\eta|\le D h(\eta)$ and $\log B\ll\log M$. Even allowing five factors of $D$ in total, this gives
$$
 -\log|\Lambda|\ll S^{26}(\log M)^3 L/M.
$$
This contradicts (10) since $S^{28}(\log M)^3=o(M\tau)$, proving (2).

## 8. Counting matched pairs with the lifting argument of PR 27

We now use the matching conditions as well. If $N(H)$ counts pairs in the family of Section 1 with $m=x+1\le H$ and **any** $y$, we obtain
$
 \boxed{N(H)\ll (\log H\log\log H)^{399/200}\log\log\log H}
 \qquad (H\to\infty). \tag{11}
$
This strengthens the fourth power of $\log H$ in [PR 27, Section 3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/696434ef82394eaaf12964ff2743121c72995433/LOSS_LIFT.md). We use its analytic per-tuple bound, independent of the finite search.

Fix $Z_0\le m<Z_0^2$ for large $Z_0$. Since $m^2=X^aY^v$, $L\le2\log m$ and $M\ll\log Z_0$. Also $T=2(d+a)<3d$. Thus (3) gives
$
 Tv\ll \log Z_0\log\log Z_0.
$
Partition into dyadic boxes $U\le T<2U$, $V_0\le v<2V_0$, and put $J_0=\max(U,V_0)$, $P_0=UV_0$. We have $P_0\le B_0=C\log Z_0\log\log Z_0$ for an absolute constant $C$. By (2), enlarging a constant to cover bounded $M$, we have
$
 a\le C' U J_0^{-1/100},\qquad b<2V_0.
$
Use the integer parts of these two upper bounds as lengths $A_0,B_1$ and discard empty boxes. Their product is $O(P_0 J_0^{-1/100})$ and $D_0=\max(A_0,B_1)\gg J_0^{99/100}$.

Let $h=\gcd(T,R)$, $i=T/h$, $j=R/h$. For fixed $h$ there are $O(P_0/h^2)$ choices of $T,R$ as both are multiples of $h$ with $R<v$. PR 27 gives at most $f\sqrt{2h}$ pairs per tuple in this interval, where $f$ counts primes $\ell\mid W=hij+aj+3bi$ with $\ell\nmid ij$ and $2^{1+\nu_2(h)}\mid\ell-1$.

For fixed $T,R$ sum $f$ over the enclosing rectangle in $a,b$. Only $O(1)$ primes per tuple exceed $D_0$ since $W\ll P_0\le J_0^2$ and $D_0\gg J_0^{99/100}$. A smaller eligible prime is at least 5, so both $j$ and $3i$ are invertible modulo $\ell$. Holding the shorter coordinate fixed gives one residue class for the longer one and at most $2D_0/\ell$ choices. Therefore
$
 \sum_{a,b} f \ll A_0 B_1 (1+\log\log(3B_0)),
$
by the reciprocal prime sum bound used in PR 27. Summing $h^{-3/2}$ bounds the box contribution by
$
 \ll P_0^2 J_0^{-1/100}(1+\log\log(3B_0)).
$

For fixed $P_0=2^k$, write $U=2^s,V_0=2^{k-s}$. Then
$
 \sum_{s=0}^k J_0^{-1/100}
 =2^{-k/200}\sum_{s=0}^k2^{-|s-k/2|/100}
 \ll P_0^{-1/200}.
$
Summing the resulting geometric progression over $P_0\le B_0$ gives $O(B_0^{399/200}(1+\log\log(3B_0)))$ pairs in the interval. Use $Z_0=(H+1)^{1/2}, (H+1)^{1/4},\ldots$ down to a fixed cutoff. The powers of $\log Z_0$ sum geometrically, and bounded $m$ allows only finitely many $K,Q$ since $m=KQ$, hence finitely many $y$. This proves (11). The bound is $o((\log H)^2)$ but still permits infinitely many pairs.

## 9. Scope of the checks

The [exact arithmetic checks](audit_sparse_loss.py) exercise the expansion, the monomial count, the position bookkeeping and both identities for $z$ on small inputs. They also check the rectangle count and dyadic weights in Section 8. See the [run log](audit_sparse_loss.log). The checks do not certify the asymptotic proof or give a usable numerical cutoff. The missing case is precisely where $a/d$ can be too small to pay for the extra positions in Section 5 with these choices of parameters.
