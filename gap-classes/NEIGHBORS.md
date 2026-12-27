# The two entries adjacent to the selected power in the same triple

Use the matching hypotheses of [§1](README.md), including exactly eight changing primes and at most nine primes in total. This proof uses only the fixed-curve lemma of §3 from that note, independently of the rank conclusion.

By [PR 117](../gap-nine/README.md), for sufficiently large $M$ exactly one $p\in\{2,3\}$ changes, and its selected occurrence is an extreme. Use [the table and support description in PR 119 §2](../gap-indices/README.md). Let $E$ be the entry carrying its large power. There are three possibilities:
$$
E=n\text{ or }m,\quad p^{\nu_p(E)}>M^{0.96},
\qquad\text{or}\qquad
E=X_h,\ h=i,j,\quad p^{\nu_p(E)-\nu_p(Y_h)}>M^{0.46}.
$$

**Theorem B.** For either of the other entries $R$ in the same triple, eventually
$$
\boxed{\gcd_{q>3,\ q\mid R}\nu_q(R)=1,}
$$
where $q$ runs through primes. In particular removing all factors of 2 and 3 never leaves a nontrivial perfect power or 1.

Each such $R$ has a prime outside $\{2,3\}$. At $i,j$ it contains the two retained rises, and if $R=n$ it contains the selected fall at $k$. These primes lie outside $\{2,3\}$ by PR 117. By [PR 115, FIXED](../gap-escape/FIXED.md), all primes of the triples outside $\{2,3\}$ eventually escape every fixed finite set, since there is just one unchanged prime and at most one fixed changing prime. Thus the squarefree parts of both neighbors tend to infinity.

For example, if $E=X_h$, then $R=n$ is one of the neighbors. Put $g=\gcd(n,m)$ and write $n/g=P^{2\alpha}$ and the part of $g$ outside $\{2,3\}$ as $P^a Q^b$ for the selected fall and rise primes at $k$. Then
$$
\gcd(a+2\alpha,b)=1.
$$
This remains true with a secondary occurrence of 2 at $k$, since $n/g$ needs no trimming. At least one of $a,b$ is odd, so $\operatorname{sf}(g)=\operatorname{sf}(n)=\operatorname{sf}(m)$ tends to infinity. In particular if an upper pair containing $m$ has an odd prime dividing its index, [PR 119 §6](../gap-indices/README.md) forces $b$ even and hence $a$ odd.

## 1. Bounding a common divisor

Suppose the conclusion fails along an unbounded sequence. Fix the role, the prime and the neighbor, and take a prime $d$ dividing all exponents of $R$ outside $\{2,3\}$. Write
$$
R=E+\sigma,\qquad t=|\sigma|\in\{1,2\},\qquad \{p,u\}=\{2,3\}.
$$
For large $M$, $\nu_p(R)=\nu_p(t)$. Thus $R/t=u^e y^d$ with $y>1$ an integer prime to 6 and $e\ge-1$. We have
$$
u^e y^d\equiv\sigma/t\bmod p^{\nu_p(E)-\nu_p(t)},\qquad
(\nu_p(E)-\nu_p(t))\log p>0.45x.
$$
Squaring gives the target 1. Write $e=dq+b$, $0\le b<d$, and $y_0=yu^q$. Then $h(y_0)\ll 1+x/d$ for the logarithmic height, since $y_0^d=(R/t)u^{-b}$. Also $d=O(x)$ from $y^d\le3R$.

If $b>0$, apply [Bugeaud–Laurent, Theorem 3 and Corollary 1](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4), as stated in [PR 119, LOCAL §5](../gap-indices/LOCAL.md), to the independent rational $p$-units $y_0,u^{-1}$ and exponents $2d,2b$. They are independent since $y$ has a prime divisor outside $\{2,3\}$. Choose height parameters $\max(1,\log p,h(y_0))$ and $\max(1,\log p,\log u)$. The normalized exponent parameter is $O(d)$. Consequently
$$
0.45x <\nu_p(y_0^{2d}-u^{-2b})\log p
\ll (1+x/d)(1+\log d)^2 .
$$
If $b=0$, $y_0$ is an integer greater than one. Lifting the exponent for $y_0^2-1$ gives the upper bound $2\log y_0+\log d$ instead, also at 2 since $y_0^2\equiv1\bmod8$. Both estimates preclude $d\to\infty$.

Pass to fixed $d$. Reducing the exponents of 2 and 3 in $R$ modulo $d$ gives, on a subsequence,
$$
R=cJ^d
$$
with $c$ fixed and $J$ a positive integer. By compactness take $J\to\gamma$ in $\mathbb Z_p$ on a further subsequence. Then $c\gamma^d=\sigma$, so $\gamma$ is a fixed nonzero algebraic number. The root is simple in characteristic zero and
$$
\nu_p(J-\gamma)=\nu_p(E)+O(1).
$$

## 2. When $E=n$ or $E=m$

Take the two coordinates $(J,1)$, the real projections and the local forms $X-\gamma Y,Y$. The joint product is $O(M^{1/d-0.96})$. The [Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) with exponent $1/2$ puts the vectors into finitely many rational lines, impossible as $J\to\infty$ in the real embedding.

## 3. When $E=X_h$ with $h=i,j$

Put $\delta=h'-h$ for the other consecutive position, and use $C=Z/W$ and $\lambda=m-n$ from the main note. Define
$$
s=E/\lambda,\qquad T=1/(C-1)=W/(Z-W).
$$
We have $\nu_p(s)\log p>0.46x$, since $\nu_p(\lambda)=\nu_p(Y_h)$. Also $\nu_p(T)=\nu_p(Y_h)>0$, by matching and $p\nmid Y_{h'}$. Using $Y_h=\lambda(1+s)$ in $C=Y_h(Y_h+\delta)/\lambda^2$ gives
$$
\lambda=\frac{\delta T(1+s)}{1-T(2s+s^2)},\qquad
J=\gamma(1+s\lambda/\sigma)^{1/d}. \tag{1}
$$
The second formula is the binomial branch tending to $\gamma$, unique locally since $\gamma$ is a simple root.

Take the 156 integer coordinates
$$
W^{12}C^e J^a\lambda^b,\qquad
0\le e\le12,\quad b=0,1,\quad 0\le a\le6-2b.
$$
The unscaled monomials are formally independent. The two functions $C,J$ are algebraically independent and $\lambda$ has degree two over their field. Indeed with $E=cJ^d-\sigma$ the equation
$$
(C-1)\lambda^2-(2E+\delta)\lambda-E(E+\delta)=0
$$
has discriminant $1+4CE(E+\delta)$, of degree one in $C$. Here $E,\lambda$ are independent indeterminates, so $C$ is transcendental over the field of $J$.

The log of the sup norm is at most $3.12x+O(1)$, and the sum of the real log absolute values is at most
$$
\left(156\cdot0.12+13\sum_{b=0}^1\sum_{a=0}^{6-2b}(a/2+b)\right)x+O(1)
=285.22x+O(1).
$$

For the local forms divide out $(Z-W)^{12}$ in the formal calculation. The coordinate series become
$$
T^{12-e}(1+T)^e J^a\lambda^b .
$$
The coefficient of $s^j$ is a polynomial in $T$ of degree at most $13+j$. In (1) the coefficient of order $j$ of $\lambda$ has degree at most $j+1$, and each occurrence of $\lambda$ in the expansion of $J$ comes with a factor $s$. Thus vanishing below order $j$ identically in $T$ costs at most $14j+j(j-1)/2$ algebraic linear conditions. An adapted basis through order 8 has total vanishing order at least
$$
\sum_{j=1}^8\left(156-14j-\frac{j(j-1)}2\right)=660 .
$$
A form of order $j$ gains valuation at least $j\nu_p(s)-O(1)$. Indeed $T$ is integral locally, the rational denominator in (1) has unit constant term and the fixed binomial coefficients of order $a$ lose at most $O_d(a+1)$ in valuation by the factorial formula. Thus the tails converge with the indicated bound for large $\nu_p(s)$, including at 2. The removed common factor is integral.

The joint product has log at most $(285.22-0.46\cdot660)x+O(1)=-18.38x+O(1)$. Apply the same Subspace Theorem with exponent one. Formal independence, taking the norm over $J$ and clearing denominators turn each exceptional relation into a fixed nonzero polynomial in $n,m$. [The fixed-curve lemma](README.md) rules out an unbounded sequence, completing the proof.
