# Erdős #850 | A power bound from the primes that change at one position

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the argument and ran the consistency checks. The original submission received [PARTIAL from Erdős Problem a Day](https://erdosproblemaday.com/submission/e299uf). This revision expands the two column counts in §5. The revision awaits review.

## 1. Statements

Let $M>N\ge3$ and $X_h=N+h,\ Y_h=M+h$ for $h=-1,0,1$. Assume that $X_h,Y_h$ have the same prime divisors for each $h$. Fix any permutation $i,j,k$ of the positions. Write

$$
Q_h=\gcd(X_h^2,Y_h),\qquad F_h=Y_h/Q_h,\qquad Z=F_iF_j.
$$

At the remaining position write $n=X_k=ga,\ m=Y_k=gb$, where $g=\gcd(n,m)$ and $\gcd(a,b)=1$. For a **fixed finite** set of primes $S$, let $[x]_S$ denote the part of $x$ supported on $S$. Define

$$
U=\frac{ab}{[ab]_S}
=\prod_{p\notin S}p^{|\nu_p(n)-\nu_p(m)|}.
$$

Thus a prime of equal multiplicity at $k$ contributes nothing to $U$, however large it is. All logarithms with subscript $M$ are to base $M$. Consider any sequence of matches with $M\to\infty$ and pass to a subsequence on which the following bounded quantities converge.

$$
\theta=\lim\log_M U,\quad \gamma=\lim\log_M g,\quad
q_h=\lim\log_M Q_h,\quad z=\lim\log_M Z=2-q_i-q_j.
$$

**Theorem A.** The following bounds hold without any multiplicity limits.

$$
\boxed{z\ge 1-\sqrt{8\theta/3}.} \tag{1}
$$

If $\theta=0$ there is a stronger joint constraint

$$
\boxed{q_i^2+q_j^2\le 2\gamma(1-\gamma),\qquad
z\ge 2-2\sqrt{\gamma(1-\gamma)}\ge1.} \tag{2}
$$

In particular, for every $\varepsilon>0$, all but finitely many matches with $U\le M^{3/32}$ have $Z\ge M^{1/2-\varepsilon}$. When all changes at $k$ occur in $S$, the exponent is $1-\varepsilon$. In this last regime each of $F_i,F_j$ separately is at least $M^{1-1/\sqrt 2-\varepsilon}$ eventually. Equality $z=1$ with $\theta=0$ forces $\gamma=q_i=q_j=1/2$.

**Theorem B.** Define the integer

$$
H_S=\prod_{p\in S}p^{\max\{\nu_p(nm),\,2\nu_p(X_i),\,2\nu_p(X_j)\}}.
$$

On any further subsequence where $\eta=\lim\log_M H_S$ exists,

$$
\boxed{z\ge 2-t+\frac{t^2-4}{4t}\left(1+\frac{t\eta}{2(t-1)}\right)
\quad(t>2).} \tag{3}
$$

**Corollary.** For $d=(1-\theta)_+$,

$$
\boxed{z\ge\frac{3d^2}{32+12d}.} \tag{6}
$$

In fact (6) gives a positive exponent whenever $\theta<1$. In particular, if $U\le\sqrt M$ then $Z\ge M^{3/152-\varepsilon}$ for all but finitely many matches, for every $\varepsilon>0$.

In particular $Z=M^{o(1)}$ requires $H_S\le M^{1+o(1)}$ and $U\ge M^{1-o(1)}$ for **every** fixed finite $S$. Section 6 proves this last assertion. The set may be arbitrarily large but must stay fixed as $M$ grows.

The bounds are asymptotic and ineffective. They give no unconditional positive exponent for $Z$ when the primes carrying the changes vary freely. They neither exhibit a match nor rule out every match. No abc estimate or finite exclusion is assumed.

## 2. Two facts about exceptional sets

We recall the fixed-curve argument from the [itsdavis research log](https://itsdavis.com/solved-conjectures/docs/erdos-woods-research/). Each fixed nonzero rational polynomial in $N,M$ vanishes on only finitely many matches.

Bounded $N$ leaves only finitely many matches, since $M$ and $M+1$ are units outside a fixed finite set of primes and differ by one. This follows from Siegel on the projective line minus $0,1,\infty$. Otherwise take an irreducible geometric component carrying infinitely many pairs with $N\to\infty$, and its smooth projective normalization over a sufficiently large number field. Discard singular points. The coordinate functions $f_1,f_2$ are both nonconstant and distinct. Delete all their poles and every other point where precisely one of $f_1+h,f_2+h$ vanishes for at least one of the three shifts.

The lifts are integral on this open curve outside a fixed finite set of places. Indeed one can extend the curve, maps and marked divisors over the ring of integers after inverting finitely many primes, keeping distinct marked points disjoint and the zero and pole supports unchanged under reduction. Integral coordinates exclude poles. Reduction to any other deleted point would give a rational prime dividing exactly one entry of a matched pair. By [Siegel's theorem, Vojta §19, including the observation after Theorem 19.1](https://math.berkeley.edu/~vojta/cime/cime.pdf#page=59), the curve has genus zero and at most two deleted points.

Let $f$ be the coordinate of larger degree $d$ (either in a tie), with $v$ poles. Riemann–Hurwitz leaves $d+v-2$ ramification away from its poles. The three fibers over $-1,0,1$ together have at least $2d+2-v$ distinct points. At most $2-v$ are deleted, so $f_1-f_2$ has at least $2d$ zeros. Yet both functions have a pole at a common limit point of a subsequence of lifts in the compact complex curve, since both coordinates tend to infinity. This gives total pole degree at most $2d-1$ for their difference, a contradiction.

We use the [p-adic Subspace Theorem, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) with as many linear forms as variables. Let $V$ be a fixed rational polynomial space of dimension $D\ge2$ in $n,m$. Evaluate a fixed basis and multiply every coordinate by the same nonzero rational scalar to obtain an integer vector $\mathbf v$ of norm at most $O(M^B)$ for a fixed $B>0$. At infinity and at each prime of a fixed finite set $P$, allow a basis change from a finite list of invertible rational matrices. Denote the resulting linear forms by $L_{\ell,v}$. Then for every $\epsilon>0$, eventually

$$
\prod_{v\in P\cup\{\infty\}}\prod_{\ell=1}^D |L_{\ell,v}(\mathbf v)|_v \ge M^{-\epsilon}. \tag{4}
$$

Indeed the vector is eventually nonzero by the fixed-curve fact. Dividing by the gcd of the integer coordinates can only decrease this product, by the product formula. A violation for large $M$ would place the primitive vector in a finite union of proper rational subspaces, using for instance exponent $\epsilon/(2B)$ in the theorem. Each subspace gives a fixed nonzero polynomial relation because the basis is independent and the common scalar cancels. The fixed-curve fact excludes all of these eventually. There are only finitely many allowed choices of forms or subsets $P$ of $S$.

We repeatedly use row elimination in a polynomial basis, ordering the monomial columns by decreasing absolute size at the place in question. Each row has a distinct first nonzero column. Its evaluated absolute value is bounded by a fixed constant times that monomial's size, including any common scalar. There are only finitely many orders and coordinate translations for fixed degrees. Ties can be broken arbitrarily.

## 3. A space of polynomials in a range of degrees

Fix integers $L,w,r_i,r_j\ge0$. Allow all monomials $X^xY^y$ with $L\le x+y\le L+w$. For each $h=i,j$, put $d_h=h-k$ and require that in the translated variables $X+d_h,Y+d_h$ all coefficients of bidegrees $(x,y)$ with $x+2y<2r_h$ vanish. These conditions have total codimension $c$ at most

$$
C=r_i(r_i+1)+r_j(r_j+1),
$$

since there are $2r_h+2(r_h-1)+\cdots+2$ prohibited pairs at each position. Put

$$
D=\sum_{s=0}^w (L+s+1)-c,\qquad
G=\sum_{s=0}^w s(L+s+1),\qquad
J=\sum_{s=0}^w (L+s)(L+s+1)/2.
$$

Use only parameters with $D\ge2$. Let $B_c$ be the sum of the $c$ largest first exponents $x$ among the allowed original monomials, counting repetitions. By symmetry this also works for $y$.

Choose a basis of the kernel with integer coefficients. Each basis polynomial $R$ satisfies $g^L\mid R(n,m)$ and $Q_h^{r_h}\mid R(n,m)$ for $h=i,j$. Indeed for $\mu=\nu_p(X_h)$, $\sigma=\nu_p(Y_h)$ we have $x\mu+y\sigma\ge r_h\min(2\mu,\sigma)$ on every allowed translated monomial. The three numbers $g,Q_i,Q_j$ divide distinct entries of the upper triple, so their pairwise gcds divide 2. Consequently the vector with entries

$$
\frac{2^{L+r_i+r_j}R(n,m)}{g^L Q_i^{r_i} Q_j^{r_j}}
$$

is integral and has polynomially bounded norm. At most one of the three base numbers has 2-adic valuation greater than one.

Apply (4) with $P$ the primes in $S$ dividing $ab$. At any such prime, matching implies $p\mid g$. For odd $p$ neither $Q_i$ nor $Q_j$ is divisible by $p$. For $p=2$, one of $n,m$ is divisible by 4 and both are even. A shift by one gives odd entries, and at a shift by two at least one entry has valuation one. Thus $\nu_2(Q_h)\le2$. The factors $Q_h^{r_h}$ in the denominator cost only a bounded factor at these places.

After division by $g^L$, an original monomial evaluates to $g^{x+y-L}a^xb^y$. At infinity the product of all such monomials is $g^G(ab)^J$. Each omitted column in the elimination costs at least $a^L$ in this product since $b>a$. At a finite prime of $P$, order by increasing valuation. The sum of the leading $x$ exponents is at least $J-B_c$, and the same holds for $y$. Ignoring the nonnegative contribution of $g^{x+y-L}$ is valid. Multiplying the resulting bounds and using (4) gives

$$
(Q_i^{r_i}Q_j^{r_j})^D
\ll M^\epsilon g^G (ab)^J a^{-Lc}[ab]_S^{-(J-B_c)}
= M^\epsilon g^G b^{Lc}(ab)^{B_c-Lc} U^{J-B_c}. \tag{5}
$$

Here and below the degrees and $S$ are fixed when $M$ tends to infinity.

## 4. Proof of Theorem A

First set $r_i=r_j=r\ge1,\ w=2r$. In this case $c=C=2r(r+1)$. To see independence, use local variables $X-Y,Y+d_h$ instead of $X+d_h,Y+d_h$. Substitution in either direction preserves the subspace of weight at least $2r$, with weights 1 and 2. For each exponent $0\le x<2r$ of $X-Y$, the coefficient polynomial in $Y$ may be prescribed modulo both $(Y+d_h)^{r-\lfloor x/2\rfloor}$. These two powers are coprime. The Chinese remainder theorem realizes both prescriptions in degree below $2(r-\lfloor x/2\rfloor)$. Including $(X-Y)^x$ gives total degree at most $2r$. Multiplication by $X^L$ is invertible modulo each local weight ideal because $-d_h\ne0$, and moves the whole construction into the required degree range. Thus all $C$ conditions are independent.

Write $K=\binom{2r+2}{3}$. Exactly $2r(2r+1)/2$ monomials have $x>L$, and we take $r$ more with $x=L$ to obtain the top $C$. Counting their excess over $L$ gives

$$
B_C=LC+\sum_{\ell=1}^{2r}\ell(2r+1-\ell)=LC+K.
$$

Direct summation gives

$$
D=(2r+1)L+r+1,\qquad G=L(C-r)+2K,\qquad
J-B_C=\frac{(2r+1)L^2+L}{2}.
$$

Since $G\le LC+2K$, $ab\le b^2$ and $gb=m$, (5) yields

$$
(Q_i Q_j)^{rD}\ll M^\epsilon m^{LC+2K} U^{J-B_C}.
$$

Take logarithms to base $M$, let $M$ tend to infinity and then $\epsilon$ to zero. Now let $r$ tend to infinity with $L/r\to\lambda>0$. This gives

$$
2-z\le 1+\frac{4}{3\lambda}+\frac{\lambda\theta}{2}.
$$

Minimization in $\lambda$ proves (1), taking $\lambda\to\infty$ when $\theta=0$.

For the joint bound, assume $\theta=0$ and return to arbitrary orders in (5). Use $c\le C$, $B_c-Lc\le wc$ and $\log_M b\to1-\gamma$. After the height limit, let $L$ tend to infinity with $w,r_i,r_j$ fixed. Since $G/D\to w/2$ and $L/D\to1/(w+1)$, we get

$$
r_iq_i+r_jq_j\le\frac{\gamma w}{2}+\frac{(1-\gamma)C}{w+1}.
$$

For any $u,v\ge0$ take $r_i=\lfloor uw\rfloor,\ r_j=\lfloor vw\rfloor$, divide by $w$ and let $w\to\infty$. This gives

$$
u q_i+v q_j\le\gamma/2+(1-\gamma)(u^2+v^2).
$$

For $\gamma<1$ take $(u,v)=(q_i,q_j)/(2(1-\gamma))$. When $\gamma=1$, scaling $u,v$ shows both $q$'s vanish. This proves the first inequality of (2). The others follow from Cauchy–Schwarz. All conclusions phrased with finitely many exceptions follow by taking convergent subsequences of any putative infinite family of exceptions.

## 5. Proof of Theorem B

Use Section 3 with $L=0,\ w=T\ge2r,\ r_i=r_j=r\ge1$ and all primes of $S$. We have

$$
D\ge (T+1)(T+2)/2-2r(r+1).
$$

If a nonnegative integer label occurs at most $b$ times among distinct columns, the sum of the labels on $D$ columns is at least $D(D-b)/(2b)$. This follows by filling the first labels to capacity, or by summing $\lfloor \ell/b\rfloor$ for $0\le\ell<D$.

At infinity use the label $T-x-y$, of capacity $T+1$. The sum of the leading degrees is at most $TD-A_0$, where

$$
A_0=\frac{D(D-T-1)}{2(T+1)},\qquad A_1=\frac{D(D-T+r-1)}{2(T-r+1)}.
$$

At each $p\in S$ choose an entry attaining the maximum defining $H_S$. For the chosen position use the monomial expansion in that position's translated coordinates, ordered by increasing valuation. The estimates below refer to the product of the $D$ local forms, including the common scalar. We allow bounded additive errors in its valuation for fixed degrees.

* At $k$, each exponent $x$ or $y$ has capacity $T+1$, giving valuation at least $A_0\nu_p(nm)$ up to bounded error.
* At $h=i$ or $j$, let $\mu=\nu_p(X_h)$, $\sigma=\nu_p(Y_h)$ and $e=\min(2\mu,\sigma)$. Each leading monomial after accounting for $Q_h^r$ contributes at least

$$
x\mu+y\sigma-re\ge x(\mu-e/2)+(x+2y-2r)e/2.
$$

The leading columns are distinct pairs of nonnegative integers satisfying $x+y\le T$ and $x+2y\ge2r$. Both labels $x$ and $x+2y-2r$ have capacity $T-r+1$.

* For a fixed $x$, put $a_x=\max(0,r-\lfloor x/2\rfloor)$. Then $a_x\le y\le T-x$. Since $x+a_x\ge r+\lceil x/2\rceil\ge r$, this gives at most $T-x-a_x+1\le T-r+1$ choices.
* Fixing the second label fixes $d=x+2y$. Now $x=d-2y$ and $\max(0,d-T)\le y\le\lfloor d/2\rfloor$. For $d\le T$ there are at most $\lfloor T/2\rfloor+1$ choices. For $d>T$ there are $T-\lceil d/2\rceil+1\le\lfloor T/2\rfloor+1$. In both cases $\lfloor T/2\rfloor+1\le T-r+1$ since $T\ge2r$.

Thus on the same $D$ columns each label has sum at least $A_1$. The coefficients $\mu-e/2$ and $e/2$ are nonnegative and sum to $\mu$, so the valuation gain is at least $A_1\mu$ up to bounded error.

For odd primes with a positive maximum, matching and the shifts ensure that every $Q$ away from the chosen position is a unit. At 2, if the maximum exceeds 2, either $\nu_2(nm)>2$ at the chosen $k$ or $\nu_2(X_h)>1$ at the chosen $h$. In the first case one of $n,m$ is a multiple of 4. In the second $X_h$ is a multiple of 4. At any other position the corresponding $Q$ has valuation at most 2. For a maximum zero, or at 2 with maximum at most 2, use the original integral vector, which suffices up to bounded error. This also handles opposite even endpoints with large valuations in different triples.

Write $A=\min(A_0,A_1/2)$. The product over the finite places is at most a constant times $H_S^{-A}$. Applying (4) gives

$$
(Q_i Q_j)^{rD} H_S^A\ll M^\epsilon (M+1)^{TD-A_0}.
$$

Take the height limit first, then let $r\to\infty$ with $T/r\to t>2$. We have $\liminf D/r^2\ge(t^2-4)/2$. In particular

$$
\liminf\frac{A_0}{rD}\ge\frac{t^2-4}{4t},\qquad
\liminf\frac{A}{rD}\ge\frac{t^2-4}{8(t-1)},
$$

where $2(t-1)\ge t$. This proves (3).

## 6. A positive exponent up to the threshold and the remaining case

At $t=2$ the continuous extension of the right side of (3) is zero, with right derivative $(\eta-1)/2$. Thus $z=0$ forces $\eta\le1$. For instance, if $\eta\ge2$ then already $t=5/2$ gives $z\ge1/10$.

For completeness put $\Delta=M-N$, $g_h=\gcd(X_h,Y_h)$ and order $i<j$. Then $g_i g_j g\le2\Delta$ because each gcd divides $\Delta$ and the only possible overlap is a factor 2 at the endpoints. Also $Q_h\mid g_h^2$ by valuations. Therefore

$$
g^2 \le \frac{4\Delta^2 Z}{Y_iY_j}<4Z.
$$

The numbers $Z X_h^2/Y_h$ for $h=i,j$ are integers. Subtracting them gives

$$
1\le (j-i)Z\left(1-\frac{\Delta^2}{Y_iY_j}\right)
<4Z\frac{N+1}{M+1}.
$$

Indeed $X_h^2/Y_h=Y_h-2\Delta+\Delta^2/Y_h$ and $0<\Delta<Y_i$. These two estimates give $\liminf\log_M N\ge 1-z$ and $2\gamma\le z$. Hence

$$
\eta\ \ge\ \lim\log_M[ab]_S\ \ge\ 2-2z-\theta
$$

using $[ab]_S\le H_S$ and $ab=nm/g^2$. For the middle limit we also pass to a subsequence on which $\log_M N$ converges.

For $d>0$ take $t=2+d/2$ in (3). Its right side is $B(\eta-\Phi)$, where

$$
B=\frac{t^2-4}{8(t-1)}\ge\frac{3d}{16},\qquad
\Phi=\frac{2(t-1)(3t-2)}{t(t+2)}
=1+\frac{(t-2)(5t-2)}{t(t+2)}\le1+\frac d2.
$$

Here $2<t\le5/2$ and $t(t+2)-(5t-2)=(t-1)(t-2)$. Thus $z\ge B(d/2-2z)$, and $z\ge(d/2)B/(1+2B)$ gives (6) by monotonicity. The case $d=0$ is immediate.

If $z=0$, we have $N=M^{1+o(1)}$ and $g=M^{o(1)}$. Hence $ab=nm/g^2=M^{2+o(1)}$, while $[ab]_S\le[nm]_S\le H_S\le M^{1+o(1)}$. Consequently

$$
U\ge M^{1-o(1)},\qquad
\operatorname{rad}(U)\mid g,\qquad \operatorname{rad}(U)=M^{o(1)}.
$$

The middle assertion follows from matching at $k$. Thus in any such family the changes outside every fixed set must carry a large product even though their distinct primes have small product. In particular their largest absolute multiplicity difference tends to infinity outside every fixed set. This leaves the possibility of large powers of varying primes.

[Exact checks](check.py) · [Output](check.log). Run `python3 check.py` in this directory. The checks test finite instances of the counts, the local estimates and the constants. The proofs above are analytic.
