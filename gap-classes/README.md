# Erdős #850 | Four ratios independent modulo every power

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Statement

Let $M>N\ge3$ be integers. For $h=-1,0,1$ put $X_h=N+h$, $Y_h=M+h$. Fix consecutive shifts $i<j$, leaving the endpoint $k$. Set
$$
n=X_k,\quad m=Y_k,\quad F_h=Y_h/\gcd(Y_h,X_h^2),\quad Z=F_iF_j,\quad x=\log M.
$$
Assume
$$
nm\text{ is a square},\qquad Z\le M^{1/100}.
$$
For each prime $p$ use the weight from [PR 115](../gap-escape/FIXED.md). Write $r_h=\nu_p(X_h)$, $w_h=\nu_p(Y_h)$ and take
$$
E_p=\max\left(\nu_p(n),\nu_p(m),\ \max_{h=i,j}2(r_h-w_h)_+,\
\max_{h=i,j:\ w_h>r_h} 2\min(2r_h,w_h)\right)
$$
with empty maximum zero. Suppose that a **fixed finite** set of primes $S_0$ satisfies
$$
\sum_{p\in S_0}E_p\log p\ \ge\ \tfrac12 x. \tag{1}
$$

**Theorem A.** For any fixed finite set $S$ of primes, form the integer matrix with rows indexed by primes $q\notin S$ and columns given by the valuations of
$$
\boxed{X_i/n,\quad X_j/n,\quad Y_i/m,\quad Y_j/m.} \tag{2}
$$
Discard zero rows. For all sufficiently large $M$ satisfying the assumptions, **the gcd of its four-row determinants is one**.

Equivalently the matrix has rank four modulo every prime simultaneously. For every integer $d\ge2$, if a product of the four ratios to integer powers has all its valuations outside $S$ divisible by $d$, all four exponents must be multiples of $d$. Indeed full rank modulo each prime gives this by successive division for each prime power in $d$. Conversely a rank failure modulo a prime would contradict that implication.

The sets $S_0,S$ need not coincide. The threshold may depend on the sets but is uniform in $d$. Even equality of corresponding prime supports is unnecessary for Theorem A.

### Application to matching triples

Suppose now that $X_h,Y_h$ have the same prime divisors at each shift, exactly eight distinct primes change exponent somewhere, and at most nine primes occur in the union of the supports. Keep the square and size assumptions above. Then (1) holds with $S_0=\{2,3\}$. Both primes occur, so one must change. The four selected extremes give $E_p\log p>0.9x$ each, and the four retained rises give $E_p\log p>0.8x$ each by [PR 115 §2](../gap-escape/README.md) and [PR 119, INPUTS](../gap-indices/INPUTS.md). A duplicated 2 is counted at its selected occurrence.

Consequently, for sufficiently large such matches, the following statements hold even if all six Pell indices are one.

* The six pair fields together have degree **16**, the maximum possible. The only relations among their square classes are the two given by multiplying the three pair products in a triple and their consequences. The six Pell units are multiplicatively independent.
* The exponent matrices at the three positions obey the simultaneous restrictions in §2. In particular **at least one of the two consecutive positions has rank two modulo each prime** when the changing small prime is selected at $k$. The position may depend on the modulus.
* **Theorem B.** In the triple containing the selected large power of the changing member of $\{2,3\}$, remove factors 2 and 3 from each of the other two entries. Each result exceeds one and has gcd of exponents **one**. See [the local proof](NEIGHBORS.md). In particular, when the small prime is selected at $i$ or $j$, the squarefree part of $\gcd(n,m)$ tends to infinity.

These are restrictions on hypothetical large examples. They supply no effective threshold, no exclusion of the case of six fundamental units and no solution of the general problem. Neither a proposed global height cutoff nor a finite search is used.

## 2. Consequences and tests

For a pair $A,A+t$ in one triple, the field is $\mathbb Q(\sqrt{A(A+t)})$ and the unit is
$$
\theta=\frac{2A+t+2\sqrt{A(A+t)}}{t},\qquad t=1,2.
$$
Modulo squares the four ratios (2) represent the four pairs containing the respective endpoint $n$ or $m$. The two remaining pair classes are the sums of the two classes in each triple. Thus the rank modulo 2 gives the asserted degree by the elementary multiquadratic degree formula. In fact every one of the 15 nonzero classes eventually has a prime outside any prescribed fixed $S$. The same relative degree holds over any fixed multiquadratic field, by including the primes from its generators in $S$. Since $nm$ is a square, among even subsets of the six labeled entries only the empty subset and $\{n,m\}$ can eventually have product a square times an $S$-unit. This follows by reducing the six labels to five with $[n]=[m]$ and using (2) as a basis of even subsets.

For independence of the units, a Galois automorphism acts on each $\theta$ by fixing or inverting it, since its norm is one. The resulting six nontrivial characters are distinct. Apply every automorphism to a multiplicative relation, take real logarithms and use character orthogonality. Each exponent times the corresponding nonzero logarithm is zero.

### A test on multiplicities alone

Enlarge $S$ to include 2. Let $A_h$ have rows $(\nu_q(X_h),\nu_q(Y_h))$ for $q\notin S$ dividing $X_hY_h$. In the matching case the three sets of row primes are disjoint, since different members of one triple can share only 2. For each prime $\ell$ let $K_h=\ker(A_h\bmod\ell)\subseteq\mathbb F_\ell^2$. The assertion of Theorem A is precisely that
$$
K_i\oplus K_j\oplus K_k\longrightarrow\mathbb F_\ell^2,\qquad
(u,v,w)\longmapsto u+v+w
\quad\text{is injective}. \tag{3}
$$
Indeed the row blocks of (2), after reordering columns, act by $A_i u,A_j v,-A_k(u+v)$.

For **every** coprime pair of integers $(a,b)$ the three gcds
$$
\gcd_{q\notin S} |a\nu_q(X_h)+b\nu_q(Y_h)|,\qquad h=-1,0,1
$$
are pairwise coprime. Otherwise the nonzero reduction of $(a,b)$ would belong to two kernels at a common prime. This includes the upper exponents, the lower exponents and the changes of multiplicity.

Let $D_h$ be the nonnegative gcd of the two-row determinants of $A_h$, zero if all vanish or fewer than two rows occur. Let $c'_h$ be the gcd of its entries, zero for an empty matrix. Then
$$
\gcd(D_i,D_j,D_k)=1,\qquad \gcd(c'_h,D_{h'})=1\quad(h\ne h').
$$
Three nontrivial kernels or one two-dimensional kernel and another nontrivial one would violate (3). Whenever two kernels are lines they must be different. These conditions together are also sufficient. At $\ell=2$ the kernel at $k$ always contains $(1,1)$, so at least one of $A_i,A_j$ has rank two modulo 2. If the class of $n$ is supported on $S$, both do.

For the nine-prime application take $S=\{2,3\}$. If the small prime is selected at $k$, the only other prime there outside $S$ is the opposite selected prime, by [PR 117 §2](../gap-nine/README.md). Hence $D_k=0$, so $\gcd(D_i,D_j)=1$ and $c'_i=c'_j=1$. In particular exact doubling on both retained rises at **both** positions requires the two integers
$$
|2r_h-w_h|\gcd(r_{h,+},r_{h,-}),\qquad h=i,j,
$$
to be coprime. Here $(r_h,w_h)$ is the selected fall row and $r_{h,\pm}$ are the two lower rise exponents at that shift. This formula follows by taking the three determinants of the rows $(r_h,w_h),(r_{h,+},2r_{h,+}),(r_{h,-},2r_{h,-})$.

### Consequences for two remaining index patterns

The following use [PR 119 §§6–7](../gap-indices/README.md) with $S=\{2,3\}$.

* If the upper pair has index two, then $k=-1$ and $Y_j=M+1$ is a square. Thus $A_j$ kills $(0,1)$ modulo 2. Since $A_k$ kills $(1,1)$, **$A_i$ must have rank two modulo 2**. In particular, if the changing small prime is the selected fall at $i$, its two retained rise rows must have odd determinant. Exact doubling on both of them is impossible.
* If the small prime is selected at $k$ and an upper pair containing $m$ has an odd prime dividing its index, the small prime must be the fall. The opposite prime has even exponent in $m$ by the short-factor argument, hence also in $n$. Thus $A_k$ is zero modulo 2, forcing **both $A_i,A_j$ to have rank two modulo 2**. At the other position of that upper pair both retained rises have even upper exponent, so the selected fall must have odd upper exponent and some retained rise must have odd lower exponent.

## 3. Fixed curves without the matching assumption

Put $\lambda=m-n$, $t_h=h-k$, and set
$$
H=\sqrt{nm},\qquad C=\frac{(m+t_i)(m+t_j)}{\lambda^2}=\frac ZW .
$$
The last fraction is reduced. Indeed $Y_i,Y_j$ are coprime and $\gcd(Y_h,\lambda^2)=\gcd(Y_h,X_h^2)$. In particular $0<W<Z$, since $Y_i,Y_j>\lambda$. We have
$$
1/Z\le1-1/C\le 2(N+1)/(M+1),\qquad n\ge M/(4Z).
$$
For the upper bound use $Y_iY_j\le(M+1)^2$ and $1-(1-u)^2\le2u$.

**Lemma.** No fixed nonzero polynomial in $n,m$ with rational coefficients vanishes on infinitely many of these pairs. Only the square and size hypotheses of §1 are needed.

Suppose otherwise. Lift the pairs to the affine curve obtained by adjoining $H^2=nm$ and take a geometric irreducible component with infinitely many integral points. Discard singular points and work over a number field of definition. By [Siegel's theorem](https://math.berkeley.edu/~vojta/cime/cime.pdf#page=59), the smooth projective model has genus zero and at most two places at infinity. Here one may normalize first, since integral dependence preserves integrality outside a fixed finite set of places. After enlarging the field parametrize by the projective line.

Let the degrees of the functions $m,C$ there be $a,e$, with $a>0$ and $e=0$ allowed. For the absolute logarithmic height, a rational function $f$ of degree $b$ satisfies $h(f(t))=b h(t)+O_f(1)$ by using coprime homogeneous forms of degree $b$ and their resultant. Since $h(C)=\log Z\le x/100$ and $h(m)=x+O(1)$, we have $e\le a/100$.

All odd-order zeros in the three fibers $m=0,-t_i,-t_j$ are zeros or poles of $C$. For the last two fibers this follows from the square denominator. At an odd-order zero of $m$, the function $n$ has odd order by $H^2=nm$. If $n$ vanishes then $\lambda$ vanishes, and if $n$ has a pole then $\lambda$ has a pole. The numerator of $C$ is nonzero at $m=0$.

There are therefore at most $2e$ such odd-order points. The ramification in these three fibers is at least $(3a-2e)/2$, by counting each even multiplicity $b$ at cost $b-1\ge b/2$ and each odd one at cost at least $(b-1)/2$. The poles of $m$ number at most two, contributing at least $a-2$. This exceeds the total $2a-2$ allowed by Riemann–Hurwitz, proving the lemma.

## 4. A fixed prime modulus and a radical of bounded weight

First fix a prime $\ell$. Suppose that rank fails modulo $\ell$ on an unbounded sequence. Fix a nonzero kernel vector on a subsequence and expand the corresponding product of (2) in the six entries. Reduce each exponent to the interval $[0,\ell-1]$. Thus
$$
P=\prod_h X_h^{\alpha_h}Y_h^{\beta_h}=D J^\ell,\quad
d_X=\frac{\sum_h\alpha_h}{\ell},\quad d_Y=\frac{\sum_h\beta_h}{\ell},
\quad d=d_X+d_Y .
$$
Here $d_X,d_Y$ are integers in $[0,2]$, since the original exponent sums vanish separately. Hence $1\le d\le4$. The positive integer $D$ is supported on $S$ with exponents below $\ell$, so it can be fixed on a subsequence. The root $J$ is a positive integer. Some entry at $i$ or $j$ has a nonzero exponent.

Use
$$
K=80,\qquad L=720,\qquad
\mathbf z=\left(W^L C^e \lambda^a m^b H^f J^\eta\right)_{e,a,b,f,\eta},
$$
where $0\le e\le L$, $a\ge0$, $b,f,\eta\in\{0,1\}$ and $a+b+f+d\eta\le K$. There are $B=(8K-4d)(L+1)$ integer coordinates, of maximum size $O(M^{K+L/100})$. Even when $\ell$ is large, we only use the first two powers of $J$.

The unscaled monomials are linearly independent as formal functions of $n,m$ over $\overline{\mathbb Q}$. Indeed $C,\lambda$ are algebraically independent, and
$$
m^2=C\lambda^2-(t_i+t_j)m-2
$$
gives degree two by its discriminant $1+4C\lambda^2$. The element $H$ has degree two over $\overline{\mathbb Q}(n,m)$. A linear factor $X_h$ or $Y_h$ with $h\ne k$ and nonzero exponent in $P$ has order zero in $nm$, so its valuation is unramified in the extension by $H$ (the residue characteristic is zero). The order of $P/D$ there is still nonzero modulo $\ell$. Thus $J$ cannot lie in that field. This also handles $\ell=2$.

We use the [Subspace Theorem with finite places, Evertse, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) at infinity and $S_0$, with $|p|_p=p^{-1}$. Each place will have a basis of $B$ fixed algebraic linear forms on the coordinates. We may choose from finitely many bases by taking subsequences. For any nested kernels below, take a basis of the smallest kernel, extend successively to bases of the larger ones, then complete to the full space. The sum of the attained vanishing orders is at least the sum of the kernel dimensions at all positive orders used. All Taylor orders in this argument are fixed before the height tends to infinity.

## 5. Real place

Set $z=1/m$, $R=\lambda/m$, $T=\sqrt{1-R}$. Formally expand in $z$ with $R$ a parameter. Use
$$
C=R^{-2}(1+t_i z)(1+t_j z),\quad H/m=T,
$$
$$
D^{1/\ell}J/m^d=(1-R)^{d_X}
\prod_h (1+t_h z/(1-R))^{\alpha_h/\ell}
          (1+t_h z)^{\beta_h/\ell}.
$$
The branches are positive at the evaluated points. Rescale columns containing $J$ by the fixed real algebraic number $D^{1/\ell}$. Divide out $W^Lm^K$ for the formal calculation. Each column has an initial factor
$$
z^{K-a-b-f-d\eta}R^{a-2e}T^f(1-R)^{\eta d_X}.
$$
After multiplication by $R^{2L}(1-R)^\nu$, its coefficient of order $\nu$ is a polynomial in $R$ plus $T$ times another polynomial, both of degree at most $2L+K+\nu$. Indeed the extra denominator exponent of $1-R$ is at most $\nu$, and $a+\eta d_X\le K$.

Vanishing below order $r$ identically in $R$ therefore costs at most $2r(2L+K+1)+r(r-1)$ rational conditions on the rescaled columns. Take an adapted basis through order $2K$. The sum of its vanishing orders is at least
$$
U=\sum_{r=1}^{2K}\max\{0,B-2r(2L+K+1)-r(r-1)\}.
$$

A row vanishing below order $r$ evaluates on $\mathbf z$ to $O(Z^L M^{K-0.99r})$. In detail, after the lower terms cancel, bound the tails **column by column**. Both $|z|$ and $|z/(1-R)|$ are at most $1/n\le4M^{-0.99}$. The finite products of fixed binomial series have absolutely convergent expansions near zero in these two arguments, so total order at least $r$, including the initial power of $z$, costs $O(n^{-r})$. Also $0<R,T<1$ and
$$
W^L R^{-2e}=W^{L-e}Z^e\big((1+t_i z)(1+t_j z)\big)^{-e}\ll Z^L.
$$
The denominators used to count conditions do not multiply the evaluated rows. The log of the absolute product at infinity is at most
$$
[B(K+L/100)-0.99 U]x+O(1). \tag{4}
$$

## 6. Finite places

For each $p\in S_0$ choose a term attaining $E_p$. These are the constructions of [PR 115 §§3–4](../gap-escape/FIXED.md), now applied separately to the two blocks $J^\eta$, of degree budgets $K$ and $K-d$. The factor $J^\eta$ is integral at $p$ and is never expanded locally.

### Endpoint or fall

Use respectively
$$
P_0=n,\quad m,\quad\text{or}\quad
(1+C)Y_h+\delta-2C\lambda=C X_h^2/Y_h,\qquad
\delta=t_{h'}-t_h=\pm1 ,
$$
where $h'$ is the other consecutive position. For a strict fall at $h$, $\nu_p(\lambda)=w_h$ and $\nu_p(P_0)=2(r_h-w_h)+\nu_p(Y_{h'})$. Thus $\nu_p(P_0)\ge E_p$ in each chosen case. If the maximum is zero the identity basis suffices.

Use the coefficient rows of
$$
C^e P_0^a\lambda^b H^f J^\eta,\qquad
a+b+f+d\eta\le K,\qquad 0\le e\le L-a-\lfloor a/2\rfloor,
$$
with binary $b,f,\eta$. They fit since expanding $P_0^a$ costs at most $a$ powers of $C$ and reducing powers of $m$ costs at most $\lfloor a/2\rfloor$ more.

To check independence use $y=Y_h/\lambda$ over $\overline{\mathbb Q}(C)$. Then
$$
\lambda=\frac{\delta y}{C-y^2},\qquad Y_h=\frac{\delta y^2}{C-y^2},\qquad
C X_h^2/Y_h=\frac{\delta C(y-1)^2}{C-y^2}.
$$
Each $P_0$ has degree two as a rational function of $y$ without cancellation. Each together with $\lambda$ recovers $m$, hence $y$. Thus $1,\lambda$ are independent over the field of $C,P_0$. The factors $H^f J^\eta$ preserve independence by §4. Complete with coordinate projections. Since $W^L C^e$ is integral, the negative log of the absolute product is at least $A E_p\log p$ with
$$
A=\sum_{b,f,\eta=0}^1\sum_{a=0}^{K-b-f-d\eta}a(L+1-a-\lfloor a/2\rfloor).
$$

### Rise

Now $w=w_h>r=r_h$, $u=\min(r,w/2)$ and $E_p=4u$. If $u$ stays bounded on a subsequence use coordinate projections at a bounded loss. Otherwise pass to $u\to\infty$. We have
$$
V=Y_h,\quad T_0=C\lambda^2=V(V+\delta),\quad
\nu_p(\lambda)=r,\quad \nu_p(T_0)=w,\quad m=V-t_h .
$$
Use the integral power series $V=(T_0-V^2)/\delta$ with zero constant term, and either sign of $H=\pm m(1-\lambda/m)^{1/2}$. The first series converges to $Y_h$ since the positive-valuation solution is unique. The second converges for large $r$ even at 2 since $\nu_p(m)\le1$. One sign gives the actual $H$ and can be fixed on a subsequence.

In a block with budget $q=K$ or $K-d$, remove $J^\eta$ and expand in $\lambda$ with $T_0=C\lambda^2$. The coefficient of order $a$ in any unscaled column is a polynomial in $C$ of degree at most $L+\lfloor a/2\rfloor$, since $m$ has nonzero constant term. Vanishing below order $s$ costs at most
$$
s(L+1)+\lfloor(s-1)^2/4\rfloor
$$
conditions. Such a row has valuation at least $su-O(1)$ on the scaled coordinates. Indeed truncate first in $\lambda,T_0$ with weights 1 and 2, respectively. All terms below weight $s$ cancel after substitution. Each remaining term has the required valuation up to bounded losses, as $W^LC^e$ is integral for the original column. To see the bound on the tail, the series in $\lambda,T_0$ converge on a fixed sufficiently small $p$-adic polydisc about zero. Their coefficients thus lose at most a constant times the weight plus a constant in valuation. Since $s$ is fixed and $u$ tends to infinity, the stated bound follows. This argument allows $\nu_p(C)<0$.

Each block has $4q(L+1)$ columns. Use adapted bases through order $4q$. The negative log of the absolute product is at least $(V_* /4) E_p\log p-O(1)$ with
$$
V_*=\sum_{q\in\{K,K-d\}}\sum_{s=1}^{4q}
\max\{0,4q(L+1)-s(L+1)-\lfloor(s-1)^2/4\rfloor\}.
$$

## 7. Conclusion for a fixed modulus

The following counts use only integer arithmetic. The last column is $50A+99U-(100K+L)B$.

| $d$ | $B$ | $A$ | $U$ | $V_*$ | Margin times 100 |
|---:|---:|---:|---:|---:|---:|
|1|458556|16033940|33278388|68096097|97649092|
|2|455672|15845417|32865976|67273070|72542634|
|3|452788|15658849|32456088|66459715|47783802|
|4|449904|15474248|32048642|65656083|23365078|

In every row $V_*\ge4A$. Combining (1), (4) and §6 bounds the log of the product over all places used by
$$
[B(K+L/100)-0.99U-0.50A]x+O(1).
$$
This is less than $-\log\|\mathbf z\|_\infty$ for large $M$. The Subspace Theorem with exponent one puts the vectors into finitely many proper rational linear subspaces. Divide a nontrivial relation by $W^L$. Formal independence gives a nonzero element in the finite extension by $H,J$. Its norm down to the rational function field in $n,m$, after clearing denominators, gives a nonzero polynomial vanishing at the pairs in question. Equivalently multiply the conjugates over the finitely many choices of the two radicals. This contradicts §3. Hence each fixed prime modulus eventually gives full rank.

## 8. Uniformity in the modulus

Suppose failures persist along an unbounded sequence. By §7 we can assume the failing primes $\ell$ tend to infinity. Rank modulo 2 is eventually four, so some integer four-row determinant is nonzero. Its entries are $O(x)$ and it is divisible by $\ell$. Thus $\ell=O(x^4)$.

The image of the matrix modulo $\ell$ has at most $\ell^3$ elements. The box of four-vectors with entries from $0$ to $\lfloor\ell^{3/4}\rfloor$ has more than $\ell^3$ points. Subtract two with the same image. We obtain a nonzero vector $v$ with $\|v\|_\infty\le\ell^{3/4}$, still nonzero modulo $\ell$. Let $Q$ be the product of the four ratios (2) with exponents $v$. It differs from one by rational rank four. Each ratio is $1+O(M^{-0.99})$ by §3. Hence
$$
0<|Q-1|\ll\ell^{3/4}M^{-0.99},\qquad
-\log|Q-1|\ge0.99x-O(\log x). \tag{5}
$$
Remove the valuations at $S$ modulo $\ell$, giving
$$
Q=y^\ell\prod_{p\in S}p^{b_p},\qquad
y\in\mathbb Q_{>0},\quad 0\le b_p<\ell.
$$
Since $h(Q)\ll x\ell^{3/4}$ and $h(y^\ell)=\ell h(y)$, we have $h(y)\ll_S 1+x/\ell^{1/4}$.

Apply [Matveev's real logarithm bound, in the multiplicative form recalled here](https://math.colgate.edu/~integers/s84/s84.pdf#page=3) to the positive rationals $y$ and the fixed primes of $S$, omitting trivial factors. The product differs from one, all exponent magnitudes are at most $\ell$, and only $y$ has varying height. Thus
$$
-\log|Q-1|\ll_S(1+\log\ell)(1+x/\ell^{1/4})=o(x).
$$
The last step uses both $\ell\to\infty$ and $\ell=O(x^4)$. This contradicts (5), proving Theorem A.

## 9. Reproduction

Run from this directory using Python 3.9 or later, with assertions enabled and Bash.

~~~sh
set -eo pipefail
python3 check.py | diff -u check.log -
~~~

[The checker](check.py) recomputes the order counts, verifies the exact margins in both proofs and checks the block test on small finite fields. It does not construct the large bases. Their independence and the uniform estimates are mathematical arguments requiring independent review.
