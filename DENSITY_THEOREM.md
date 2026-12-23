# Almost every positive integer has no Erdős #850 partner

23 December 2026 · Erdős problem #850 · Version 2, proposed for review

For a positive integer $n$ write $P(n)$ for its set of prime divisors.
Call positive integers $x\neq y$ **partners** if

$$
P(x)=P(y),\qquad P(x+1)=P(y+1),\qquad P(x+2)=P(y+2).
$$

Problem #850 asks whether partners exist. Put

$$
N(X)=\#\{1\le x\le X:\ x \text{ has a partner } y \text{ of any size}\}.
$$

Write $L=\log X$ and $\mathcal L=\log L=\log\log X$.

**Theorem 1.**
$$
N(X)\ll X\,\frac{(\log\log X)^{8}}{(\log X)^{1/2}}.
$$

So the set of integers with a partner has natural density zero, and the
saving is almost a square root of the logarithm. Equivalently, for
almost every $x$ the ordered triple $(P(x),P(x+1),P(x+2))$ determines
$x$ among all positive integers. The partner is not bounded in terms of
$X$: it may be smaller or larger than $x$ and of arbitrary height.

**Theorem 2.** For each position $i\in\{0,1,2\}$, the test $E_i$ of
Section 1, which depends on $x$ alone, satisfies
$\#\{x\le X:E_i(x)\}\ll X\,\mathcal L^{8}L^{-(3-2\sqrt2)}$.

The proof is unconditional. It uses Størmer's theorem on Pell
equations, quadratic reciprocity through the Kronecker symbol, a
weighted form of Brun's pure sieve, the Pólya–Vinogradov inequality and
Mertens' theorems. It does not assume an abc estimate. It does not show
that the exceptional set is empty, and the implied constants give no
useful finite cutoff.

The key device comes from the project note
[JOINT_RANK.md](JOINT_RANK.md). A start failing at two positions is
charged to the one with fewer small prime factors, using multiplicative
weights, so the second failure is exploited without any independence
assumption. Version 1 of this note (commit `799eb3c`) proved only the
exponent $0.0411$, by the method of [DENSITY_RANK.md](DENSITY_RANK.md).

## 1. The certificate

Fix a start $x\ge1$ and write $n_t=x+t$ for $t=0,1,2$. For a position
$i$ the two other terms are $n_i-h$ with $h$ in the offset set

$$
H_0=\{-1,-2\},\qquad H_1=\{1,-1\},\qquad H_2=\{2,1\}.
$$

An odd prime cannot divide two of the three terms, since their
differences are $\pm1,\pm2$. Parentheses $(a/q)$ denote the Legendre
symbol modulo an odd prime $q\nmid a$.

**Definition.** Position $i$ *fails* at $x$, written $E_i(x)$, if there
is a squarefree integer $d>1$ with $d\mid n_i$ and $(d/q)=1$ for every
odd prime $q$ dividing $n_i-h$ for some $h\in H_i$.

Over $\mathbb F_2$ this says that the matrix with a column for each
prime $p\mid n_i$, a row for each odd prime $q$ of the other two terms,
and entry $1$ exactly when $(p/q)=-1$, has a nonzero kernel vector.

**Lemma 1.0 (Størmer, 1897).** Let $D>0$ be an integer that is not a
square, not necessarily squarefree, and let $\varepsilon=u_1+v_1\sqrt D$
be the least solution of $u^2-Dv^2=1$ with $u_1,v_1\ge1$. If
$u^2-Dv^2=1$ with $u,v\ge1$ and every prime factor of $v$ divides $D$,
then $u+v\sqrt D=\varepsilon$.

This is classical; see [Klazar's exposition, Theorem 2](https://kam.mff.cuni.cz/~klazar/stormer.pdf)
and [Yuan, Luo and Togbé, Theorem 3.1](https://arxiv.org/abs/2210.12576).
Because $D$ below is usually not squarefree, we include the short proof.

*Proof.* We have $u+v\sqrt D=\varepsilon^n$ for some $n\ge1$. Suppose
$n>1$, take a prime $\ell\mid n$ and put
$\eta=\varepsilon^{n/\ell}=x'+y'\sqrt D$, so $x'\ge u_1\ge2$ and
$\gcd(x',D)=1$. Then $v=y'Q$ with
$Q=\sum_{j\ \mathrm{odd}}\binom{\ell}{j}x'^{\ell-j}(y'^2D)^{(j-1)/2}$,
and every prime of $Q$ divides $D$. If $\ell=2$, then $Q=2x'$, and the
prime factors of $x'>1$ do not divide $D$, a contradiction. Let $\ell$
be odd. For each prime $p\mid D$ we have $Q\equiv\ell x'^{\ell-1}\pmod p$,
so $p\mid Q$ forces $p=\ell$. As $Q>1$, $Q$ is a power of $\ell$ and
$\ell\mid D$. If $\ell\ge5$, every term with $j\ge3$ is divisible by
$\ell^2$ (by $\binom{\ell}{j}$ and $D$ for $j<\ell$, and by
$D^{(\ell-1)/2}$ for $j=\ell$), while $v_\ell(\ell x'^{\ell-1})=1$.
(Note $\ell\nmid x'$, since $\ell\mid D$ and $\gcd(x',D)=1$.)
Hence $Q=\ell$, contradicting $Q\ge\ell x'^{\ell-1}>\ell$. If $\ell=3$,
then $Q=3x'^2+Dy'^2=4x'^2-1=(2x'-1)(2x'+1)$. This is a product of two
coprime factors $>1$, so it is not a power of 3. $\square$

**Lemma 1.1 (Størmer separation).** Let $x\neq y$ be partners and let
$s_t$ be the squarefree part of $n_t\,(y+t)$. Then $s_0,s_1,s_2$ are
pairwise distinct. Hence $s_t>1$ for at least two positions $t$.

*Proof.* Take two positions $t<t'$ and suppose $s_t=s_{t'}$. Put
$a=n_tn_{t'}$ and $b=(y+t)(y+t')$. Then $ab$ is a square, and
$P(a)=P(b)$. Write $a$ and $b$ as $M^2-1$: if $t'-t=2$ use
$x(x+2)=(x+1)^2-1$, and if $t'-t=1$ multiply by 4 and use
$4u(u+1)=(2u+1)^2-1$. In both cases we get integers $M_x,M_y\ge2$,
distinct because $x\ne y$, with $M_x^2-1$ and $M_y^2-1$ having the same
prime set $\mathcal P$ and the same squarefree part. (The factor 4 is
common to both and changes neither property.) Say $M_y>M_x$; the
argument is symmetric.

Let $D=\prod_{p\in\mathcal P}p^{e_p}$, where $e_p=1$ if $p$ has odd
valuation in $M_y^2-1$ and $e_p=2$ otherwise. Then $M_y^2-1=Dw^2$ with
every prime of $w$ in $\mathcal P$. The number $M_x^2-1$ has the same
squarefree part and the same prime set, so each prime with $e_p=2$
occurs in it with even valuation at least 2. Hence $M_x^2-1=Du^2$ with
$u$ supported on $\mathcal P$. $D$ is not a square, since otherwise
$M_y^2-1$ would be a positive square. Thus $(M_x,u)$ and $(M_y,w)$ are
two distinct positive solutions of $X^2-DY^2=1$ satisfying the
condition of Lemma 1.0. Both would equal $\varepsilon$, which is
impossible. $\square$

**Lemma 1.2 (Legendre condition).** Let $x\ne y$ be partners. If
$s_i>1$, then $d=s_i$ witnesses $E_i(x)$.

*Proof.* Since $P(n_i)=P(y+i)$, the squarefree part of
$n_i(y+i)$ divides $n_i$. Let $q$ be an odd prime dividing $n_t$, with
$t\ne i$. Then $q\mid y+t$, so $y\equiv x\pmod q$ and
$y+i\equiv n_i\not\equiv0\pmod q$. Hence $n_i(y+i)\equiv n_i^2$ is a
nonzero square modulo $q$. As $n_i(y+i)=s_i r^2$ with $q\nmid r$, we
get $(s_i/q)=1$. $\square$

**Corollary 1.3.** A start with a partner fails at least two of the
three positions. In particular it satisfies $E_0(x)$ or $E_1(x)$.

In what follows, for an ordered triple $(i,j,k)$ of distinct positions
we put $h_j=i-j$ and $h_k=i-k$, so that $n_j=n_i-h_j$, $n_k=n_i-h_k$
and $\{h_j,h_k\}=H_i$.

## 2. Analytic tools

All primes $q$ below are odd, and $C$ denotes an absolute constant,
not always the same. We assume throughout that $X\ge X_0$ is large
enough for the finitely many explicit inequalities used. Fix

$$
z=\exp\Bigl(\frac{L}{1000\,\mathcal L}\Bigr),\qquad
\mathcal Q=\{q\ \text{prime}:5\le q\le z\},\qquad T=\lceil40\mathcal L\rceil,
$$

and let $w(N)$ count the primes of $\mathcal Q$ dividing $N$. Write
$w_t=w(n_t)$.

**(M) Mertens and Chebyshev.**
- $\sum_{p\le y}1/p=\log\log y+O(1)$.
- $\sum_{p\le y}(\log p)/p=\log y+O(1)$.
- $\sum_{p\le y}1/(p-1)=\log\log y+O(1)$.
- $\prod_{5\le q\le y}(1-3/q)\gg(\log y)^{-3}$.
- $\theta(t)=\sum_{p\le t}\log p\le2t$.

Also $\log\log z=\mathcal L-O(\log\mathcal L)$, so $\log z\ge L/(1000\mathcal L)$
and $(\log z)^{-1}\le1000\mathcal L/L$.

**Lemma 2.0 (few small primes).** The number of $x\le X$ with
$w_0+w_1+w_2>T$ is $O(XL^{-20})$.

*Proof.* Such an $x$ has a set of $T$ primes of $\mathcal Q$, each
dividing a specified one of the three terms. Each choice allows at
most $X/\prod+1$ starts. Summing over choices gives at most
$X(3\sum_{q\in\mathcal Q}1/q)^T/T!+(3z)^T\le X(3e\mathcal L/T)^T+X^{0.05}$,
since $\sum_{q\in\mathcal Q}1/q\le\log\log z\le\mathcal L$ for large $X$. Here $3e\mathcal L/T\le0.21$ and $0.21^{40\mathcal L}<L^{-60}$. $\square$

**Lemma 2.1 (weighted sieve).** Let $I$ be a half-open interval of
length $Y\ge X^{1/3}$. For each $q\in\mathcal Q$ let
$\Omega_q\subset\mathbb Z/q$ have $\nu_q\le3$ elements, with weights
$b_{q,s}\in[0,2]$ for $s\in\Omega_q$. For an integer $t$ put
$g(t)=\prod b_{q,\,t\bmod q}$, the product over $q\in\mathcal Q$ with
$t\bmod q\in\Omega_q$. Let $\mathrm{hit}(t)$ be the number of such $q$. Then

$$
\sum_{\substack{t\in I\\ \mathrm{hit}(t)\le T}}g(t)
\le C\,Y\prod_{q\in\mathcal Q}\Bigl(1+\frac1q\sum_{s\in\Omega_q}(b_{q,s}-1)\Bigr).
$$

*Proof.* Each $t$ counted has a *specification*: the set $S$ of hit
primes, with $|S|\le T$, and the class $s_q\in\Omega_q$ for each
$q\in S$. Then $g(t)=\prod_{q\in S}b_{q,s_q}$. Fix a specification and
put $D=\prod_{q\in S}q\le z^T\le e^{0.05L}$. Its integers $t$ lie in one
class modulo $D$ and avoid $\Omega_q$ for each $q\in\mathcal Q\setminus S$.
Write $t=Du+r$. Then $u$ runs over an interval of length
$Y/D\ge e^{0.28L}$, and avoids $\nu_q$ classes for each
$q\in\mathcal Q\setminus S$, since $q\nmid D$.

Apply Brun's pure sieve. Let $\rho_q=\nu_q/q$ and
$s=\sum\rho_q\le3\log\log z+3$, and let $J=2\lceil9\log\log z+9\rceil$,
which is even and satisfies $J\ge2es$. Inclusion–exclusion truncated at
the even depth $J$ (Bonferroni) bounds the count by
$\sum_{|R|\le J}(-1)^{|R|}N_R$, where $R$ runs over sets of primes of
$\mathcal Q\setminus S$ and $N_R$ counts the $u$ lying in $\Omega_q$
for all $q\in R$. By the Chinese remainder theorem,
$N_R=(Y/D)\prod_{q\in R}\rho_q+\theta_R\prod_{q\in R}\nu_q$ with
$|\theta_R|\le1$. Also
$\sum_{r\le J}(-1)^re_r(\rho)\le\prod(1-\rho_q)+\sum_{r>J}e_r(\rho)$ and
$e_r(\rho)\le s^r/r!$, where $e_r$ is the elementary symmetric function.
So the count is at most

$$
\frac YD\prod_{q\notin S}(1-\rho_q)+\frac YD\sum_{j>J}\frac{s^j}{j!}+\Bigl(1+\sum_q\nu_q\Bigr)^J.
$$

The middle term is at most $(Y/D)2^{1-J}\le(Y/D)(\log z)^{-12}$. The last
term is at most $(3z)^J\le\exp\bigl((18\mathcal L+20)(L/(1000\mathcal L)+2)\bigr)\le e^{0.02L}$.
Both are $O((Y/D)(\log z)^{-3})$, hence
$O\bigl((Y/D)\prod_{q\notin S}(1-\rho_q)\bigr)$ by (M). So this
specification contributes at most
$C\,Y\prod_{q\in S}(b_{q,s_q}/q)\prod_{q\in\mathcal Q\setminus S}(1-\rho_q)$.
Extend the sum to all subsets $S\subset\mathcal Q$ and all choices of
classes; every term is nonnegative. The total is

$$
C\,Y\prod_{q\in\mathcal Q}\Bigl(1-\rho_q+\frac1q\sum_{s}b_{q,s}\Bigr)
=C\,Y\prod_{q\in\mathcal Q}\Bigl(1+\frac1q\sum_s(b_{q,s}-1)\Bigr).\qquad\square
$$

**Lemma 2.2 (character sums).** Let $A$ be a nonzero integer that is
not a square, and $z\ge2$. Then

$$
\sum_{\substack{q\le z\\ q\nmid A}}\frac{(A/q)}{q}\le\log\log(16|A|)+C.
$$

*Proof.* Let $\chi=(4A/\cdot)$ be the Kronecker symbol. Because
$4A\equiv0\pmod4$ is not a square, $\chi$ is a real nonprincipal
Dirichlet character modulo $k=4|A|\ge4$, with $\chi(2)=0$ and
$\chi(q)=(A/q)$ for odd primes $q\nmid A$. Let $\sigma=1+1/\log z$.
Partial summation with $|\sum_{a<m\le b}\chi(m)|\le k$ gives
$0<L(\sigma,\chi)\le\sum_{m\le k}m^{-1}+1\le\log k+2$; positivity
comes from the Euler product. Taking logarithms in the Euler product,
$\sum_p\chi(p)p^{-\sigma}\le\log L(\sigma,\chi)+\sum_p\sum_{j\ge2}p^{-j}
\le\log(\log k+2)+1$. Next, $1-e^{-u}\le u$ gives

$$
\sum_{q\le z}\Bigl(\frac1q-\frac1{q^\sigma}\Bigr)\le\sum_{q\le z}\frac{\log q}{q\log z}=O(1),
$$

and by partial summation with $\theta(t)\le2t$,

$$
\sum_{p>z}p^{-\sigma}\le\frac{1}{\log z}\int_z^\infty t^{-\sigma}\,d\theta(t)
\le\frac{2\sigma}{\log z}\int_z^\infty t^{-\sigma}dt=\frac{2\sigma}{e}\le2.
$$

Combining these three estimates gives the claim. $\square$


For a nonsquare integer $A$ write $\chi_A=(4A/\cdot)$, and put
$B(A)=L(\sigma,\chi_A)$ with $\sigma=1+1/\log z$. The proof of
Lemma 2.2 shows

$$
\sum_{q\in\mathcal Q}\frac{\chi_A(q)}q\le\log B(A)+C,\qquad 0<B(A)\le\log(4|A|)+2. \tag{2.1}
$$

Lemma 2.2 bounds the sum over all odd $q\le z$ by
$\log(\log k+2)+C$, where $\log(\log k+2)$ arose as an upper bound for
$\log L(\sigma,\chi)$. The same chain of inequalities gives the first
bound in (2.1). Removing $q=3$ changes the sum by at most $1/3$.

**Lemma 2.4 (L-values are small on average).** There is $M_0$ such
that the following holds for $M\ge M_0$, every $c\in\{\pm1,\pm2\}$ and
every $\sigma\in(1,2]$. The number of $m\in(M,2M]$ with $cm$ not a
square and $L(\sigma,\chi_{cm})>16\log\log M+3$ is at most $M(\log M)^{-12}$.

*Proof.* Write $\chi=\chi_{cm}$. It is a real nonprincipal character
modulo $k=4|c|m\le16M$, with $\chi(n)=0$ for even $n$ and
$\chi(n)=(cm/n)$ (Jacobi symbol) for odd $n$.

We use the Pólya–Vinogradov inequality for primitive characters
(see [Montgomery–Vaughan, *Multiplicative Number Theory I*, §9.4](https://doi.org/10.1017/CBO9780511618314), or Davenport, *Multiplicative Number Theory*, Ch. 23).
For a nonprincipal $\psi$ modulo $k$, reduce to the inducing primitive
character by Möbius inversion over the primes dividing $k$ but not the
conductor. This gives $|\sum_{n\le N}\psi(n)|\le C\,2^{\omega(k)}\sqrt k\log k\le k^{0.6}$
for large $k$.

Put $Y_0=(\log M)^{16}$ and $U=M^{3/4}$, and split
$L(\sigma,\chi)=\sum_{n\le Y_0}+S(m)+R(m)$, where $S(m)$ is the sum over
$Y_0<n\le U$. Trivially $|\sum_{n\le Y_0}|\le1+\log Y_0$. By partial
summation, $|R(m)|\le2(16M)^{0.6}U^{-1}\le1$.

For $S$, take the second moment over **all** $m\in(M,2M]$. Since
$(cm/a)(cm/b)=(c/ab)(m/ab)$ and $(ab)^{-\sigma}\le(ab)^{-1}$,

$$
\sum_{M<m\le2M}S(m)^2\le\sum_{\substack{a,b\in(Y_0,U]\\ \text{odd}}}\frac1{ab}
\Bigl|\sum_{M<m\le2M}\Bigl(\frac m{ab}\Bigr)\Bigr|.
$$

- **$ab$ not a square.** Then $(\cdot/ab)$ is a nonprincipal character
  modulo $ab$, and the inner sum is at most $2(ab)^{0.6}$. These terms
  contribute at most $2(\sum_{a\le U}a^{-0.4})^2\ll U^{1.2}\le M^{0.9}$.
- **$ab$ a square.** Write $a=sr^2$, $b=st^2$ with $s$ squarefree. Use
  $\sum_{r\ge R}r^{-2}\le2\min(1,1/R)$ with $R=\sqrt{Y_0/s}$, and the
  inner sum is at most $M$. These terms contribute at most

$$
M\sum_{s\ge1}\frac{4}{s^2}\min\Bigl(1,\frac s{Y_0}\Bigr)\ll M\,\frac{\log Y_0}{Y_0}.
$$

So $\sum_mS(m)^2\le M(\log M)^{-14}$ for large $M$, and at most
$M(\log M)^{-14}$ values of $m$ have $|S(m)|>1$. For every other $m$,
$L(\sigma,\chi)\le1+\log Y_0+1+1=16\log\log M+3$. $\square$

**Lemma 2.5 (weighted reciprocal sums).** For $1/2\le A\le1$ and
$c\in\{\pm1,\pm2\}$,

$$
\sum_{m\le\sqrt{X+2}}\frac{A^{w(m)}}m\ll L^A\mathcal L^{1-A},\qquad
\sum_{\substack{m\le\sqrt{X+2}\\ cm\ \text{nonsquare}}}\frac{A^{w(m)}}m\,B(cm)^2\ll L^A\mathcal L^{3}.
$$

*Proof.* The first sum is at most
$\prod_{p\le\sqrt{X+2}}(1+\gamma_p/(p-1))$, where $\gamma_p=A$ for
$p\in\mathcal Q$ and $\gamma_p=1$ otherwise. By (M) this is
$\ll\exp(\log L-(1-A)\log\log z)\ll L(\log z)^{A-1}\ll L^A\mathcal L^{1-A}$.

For the second sum, split into dyadic blocks $(M,2M]$. Blocks with
$M<M_0$ contribute $O(1)$. Take a block with $M\ge M_0$.
- Outside the exceptional set of Lemma 2.4, applied with
  $\sigma=1+1/\log z$, we have $B(cm)\le16\log\log M+3\le17\mathcal L$.
  Summed over all blocks, these terms contribute at most
  $(17\mathcal L)^2$ times the first sum.
- Exceptional terms have $B(cm)\le\log(16M)+2\le2\log M$ by (2.1), and
  $A^{w}\le1$. They contribute at most
  $M^{-1}\cdot M(\log M)^{-12}\cdot4(\log M)^2$ per block, which is
  summable over $M=2^r$. $\square$

## 3. The witness and its cofactor

**Lemma 3.1.** Suppose $E_i(x)$ holds, and write $n=n_i$ and
$H_i=\{h_1,h_2\}$; in this lemma $h_1,h_2$ simply list the two offsets.
Then there exist $m\mid n$ with $1\le m\le\sqrt n$ and a case label
$\kappa\in\{1,2\}$ with the following property. Put $A_h=m$ in case 1
and $A_h=hm$ in case 2. Then for each $h\in H_i$ and each odd prime $q\mid n-h$ we have $q\nmid A_h$ and
$(A_h/q)=1$. Moreover at least one of $A_{h_1},A_{h_2}$ is not a
square, and both are nonsquares unless we are in case 2 with $m$ a
square or twice a square.

*Proof.* Let $d$ witness $E_i(x)$ and $e=n/d$. Let $q$ be an odd prime
dividing $n-h$. Then $q\nmid n$, as $q\nmid h$. If $d\le e$, take
$m=d$ (case 1), so $(A_h/q)=(d/q)=1$. Otherwise take $m=e<\sqrt n$
(case 2). From $de\equiv h\pmod q$ and $(d/q)=1$ we get $(e/q)=(h/q)$,
so $(he/q)=1$. In case 1, $m=d>1$ is squarefree, hence not a square.
In case 2, if $h_1m$ and $h_2m$ were both squares then $h_1h_2$ would
be a square, but $h_1h_2\in\{2,-1,2\}$. If one of them, $hm$, is a
square, then $h>0$, so $h\in\{1,2\}$ and $m$ is a square or twice a
square. $\square$

Call a pair $(m,\kappa)$ from Lemma 3.1 **special** if one of
$A_{h_1},A_{h_2}$ is a square. By Lemma 3.1, $m$ is then a square or
twice a square, and the other $A_h$ is not a square. Each $A_h$ is of
the form $cm$ with $c\in\{\pm1,\pm2\}$, as in Lemmas 2.4–2.5.

## 4. The weighted count

**Proposition 4.1.** Let $(i,j,k)$ be an ordered triple of distinct
positions, $1/2\le A\le1$ and $1\le b_j,b_k\le2$. Let $\mathcal X$ be
the set of $x\le X$ with $w_0+w_1+w_2\le T$ for which $E_i(x)$ holds
with a non-special pair $(m,\kappa)$. Then

$$
\sum_{x\in\mathcal X}A^{w_i}b_j^{w_j}b_k^{w_k}\ll X\mathcal L^{8}L^{2A-3+(b_j+b_k)/2}.
$$

*Proof.* Put $n=n_i$. For each $x\in\mathcal X$ fix one non-special
pair $(m,\kappa)$, and write $n=m\ell$ with $1\le\ell\le(X+2)/m$. For
$t=j,k$ put $A_t=m$ in case 1 and $A_t=h_tm$ in case 2, and
$\chi_t=\chi_{A_t}$. Grouping starts by their pair, it suffices to
bound, for each $(m,\kappa)$, the sum $\Sigma(m,\kappa)$ of
$A^{w_i}b_j^{w_j}b_k^{w_k}$ over the $\ell$ for which $(m,\kappa)$
satisfies the conclusion of Lemma 3.1 and the triple has at most $T$
primes of $\mathcal Q$.

We majorize $\Sigma(m,\kappa)$ by a sum to which Lemma 2.1 applies. A prime
$q\in\mathcal Q$ with $q\mid m$ divides $n$ for every $\ell$, and these
primes contribute the constant factor $A^{w(m)}$. For $q\in\mathcal Q$
with $q\nmid m$, take the three classes of $\ell$ modulo $q$

$$
\ell\equiv0\ \ (\text{weight }A),\qquad
m\ell\equiv h_t\ \ (\text{weight }b_t\cdot\mathbf 1[\chi_t(q)=1]),\quad t=j,k.
$$

They are distinct, since $0,h_j,h_k$ are distinct with differences at
most $3<q$, and all weights lie in $[0,2]$. The first class means
$q\mid n$, and the class for $t$ means $q\mid n_t$. If $q\mid n_t$,
Lemma 3.1 gives $\chi_t(q)=(A_t/q)=1$, so the weight is $b_t$. Hence
the product of the local weights at $\ell$ is exactly
$A^{w_i-w(m)}b_j^{w_j}b_k^{w_k}$. Also $\mathrm{hit}(\ell)\le w_0+w_1+w_2\le T$.
Lemma 2.1, with $Y=(X+2)/m\ge X^{1/2}$, gives

$$
\Sigma(m,\kappa)\le C\frac{X}{m}A^{w(m)}\prod_{\substack{q\in\mathcal Q\\q\nmid m}}
\Bigl(1+\frac{E+\tfrac12b_j\chi_j(q)+\tfrac12b_k\chi_k(q)}q\Bigr),
\qquad E=A-3+\frac{b_j+b_k}2\in[-\tfrac32,0].
$$

Here we used $\mathbf 1[\chi(q)=1]=(1+\chi(q))/2$, valid since
$q\nmid4A_t$. Now use $1+u\le e^u$.

- **Constant term.** Since $E\le0$,
  $E\sum_{q\in\mathcal Q,\,q\nmid m}1/q\le E(\log\log z-C)+2\sum_{q\mid m}1/q$.
  Also $\sum_{q\mid m}1/q\le\log\log(\omega(m)+2)+C\le\log\mathcal L+C$.
- **Character terms.** They vanish at $q\mid m$ and are bounded by (2.1).

Therefore

$$
\Sigma(m,\kappa)\ll\frac Xm A^{w(m)}\mathcal L^{2}(\log z)^{E}B(A_j)^{b_j/2}B(A_k)^{b_k/2}
\le\frac{3X}m A^{w(m)}\mathcal L^{2}(\log z)^{E}\bigl(1+B(A_j)^2+B(A_k)^2\bigr).
$$

This uses $b_t/2\le1$ and $(1+B_j)(1+B_k)\le3(1+B_j^2+B_k^2)$. Both
$A_t$ are nonsquares, because $(m,\kappa)$ is not special. Now sum over
$m\le\sqrt{X+2}$ and both cases with Lemma 2.5, and use
$(\log z)^E\le L^E(1000\mathcal L)^{2}$. The total is
$\ll X\mathcal L^{2}\cdot L^{E}\mathcal L^{2}\cdot L^{A}\mathcal L^{3}$,
which is at most the claim. (The power of $\mathcal L$ is not optimized;
[JOINT_RANK.md](JOINT_RANK.md) states 7.) $\square$

**Lemma 4.2 (special pairs).** The number of $x\le X$ with
$w_0+w_1+w_2\le T$ for which $E_i(x)$ holds with a special pair is
$\ll X\mathcal L^2L^{-1/2}$.

*Proof.* Fix a special pair $(m,\kappa)$, so $m=r^2$ or $2r^2$. Let $t$ be
the offset for which $A_t$ is not a square. Count the
$\ell\le(X+2)/m$ with weight 1 everywhere except on the class
$m\ell\equiv h_t$ modulo each $q\in\mathcal Q$ with $q\nmid m$, which
gets weight $\mathbf 1[\chi_t(q)=1]$. As in Proposition 4.1, Lemma 2.1
and (2.1) give $\ll(X/m)\,\mathcal L\,(\log z)^{-1/2}B(A_t)^{1/2}$, and
$B(A_t)\le\log(8m)+2$. The sum of $(\log16m)^{1/2}/m$ over squares and
twice squares converges, and $(\log z)^{-1/2}\ll\mathcal L^{1/2}L^{-1/2}$. $\square$

## 5. Proof of the theorems

*Proof of Theorem 1.* By Lemma 2.0 we may discard the starts with
$w_0+w_1+w_2>T$. Let $x$ be any other start with a partner. By
Corollary 1.3 two positions fail. Label them $i$ and $j$ so that
$w_i\le w_j$, and let $k$ be the third position.
- If $E_i(x)$ holds with a special pair, $x$ is counted by Lemma 4.2.
- Otherwise $x\in\mathcal X$ for $(i,j,k)$, and
  $1\le2^{w_j-w_i}=(1/2)^{w_i}2^{w_j}1^{w_k}$. Proposition 4.1 with
  $(A,b_j,b_k)=(1/2,2,1)$ has exponent $2A-3+(b_j+b_k)/2=-1/2$.

Summing over the six ordered triples gives $N(X)\ll X\mathcal L^8L^{-1/2}$. $\square$

*Proof of Theorem 2.* Discard as before, and let $E_i(x)$ hold.
- If a special pair witnesses it, use Lemma 4.2.
- If $w_i\le w_j+w_k$, then $1\le(1/\sqrt2)^{w_i}(\sqrt2)^{w_j+w_k}$.
  Proposition 4.1 with $(A,b_j,b_k)=(1/\sqrt2,\sqrt2,\sqrt2)$ has
  exponent $2\sqrt2-3$.
- If $w_i>w_j+w_k$, drop the failure condition. Bound
  $\sum_{x\le X}(\sqrt2)^{w_i}(1/\sqrt2)^{w_j+w_k}$ by Lemma 2.1 applied
  directly to $x$, with classes $x\equiv-i,-j,-k$ modulo $q$ and weights
  $\sqrt2,1/\sqrt2,1/\sqrt2$. This gives
  $X\exp\bigl((2\sqrt2-3)(\log\log z-C)\bigr)\ll X\mathcal L\,L^{-(3-2\sqrt2)}$. $\square$

## 6. Remarks, scope and numerics

1. **What is proved.** The set of $x$ having a partner of any size
   has density zero, with saving $(\log X)^{1/2-o(1)}$. The proof
   bounds the larger set of $x$ at which at least two of the tests
   $E_0,E_1,E_2$ hold, which involves no partner: that set is also
   $\ll X\mathcal L^8L^{-1/2}$. Theorem 2
   concerns a single test $E_i$, which depends on $x$ only. Nothing here
   excludes an infinite exceptional set, and the problem remains open.
2. **Limits of the method.** The exponent $1/2$ comes from charging
   to the position with fewer small primes. The project note
   [SHARP_RANK.md](SHARP_RANK.md) proposes the exponent $3-\sqrt6=0.5505$
   for the two-failure test, together with a matching lower bound for
   *test failures*. If that is right, no argument based only on the
   event that two of these Legendre tests fail can save more than
   $(\log X)^{0.551}$. That note has
   not been independently checked and is not used here. Version 1 of
   this note obtained $0.0411$ from a single failing position and the
   cofactor-size splitting of [DENSITY_RANK.md](DENSITY_RANK.md). The
   weighting of Proposition 4.1 supersedes it.
3. **Numerical behaviour (evidence only).**
   [density/criterion_scan.c](density/criterion_scan.c) computes, for
   $x\le X$, the events $E_0,E_1,E_2$ and the event "at least two
   positions fail", which is the necessary condition of
   Corollary 1.3. It is cross-checked against the brute-force
   enumeration of all squarefree divisors in
   [density/brute_check.py](density/brute_check.py) for $x\le3000$.
   The adversarial reviewer reproduced the counts through $10^5$ with
   a separate Python implementation that uses Jacobi symbols. That
   script and the reviewer's other tests are archived in
   [density/review/](density/review/) with their logs.
   Checkpoints are at powers of 10 and at $3\cdot10^7$ only.

   | $X$ | $\#E_0$ | $\ge2$ failing | proportion failing $\ge2$ |
   |---:|---:|---:|---:|
   | $10^3$ | 287 | 252 | 0.2520 |
   | $10^4$ | 3,026 | 2,718 | 0.2718 |
   | $10^5$ | 31,182 | 28,149 | 0.2815 |
   | $10^6$ | 311,994 | 281,545 | 0.2815 |
   | $10^7$ | 3,100,950 | 2,768,636 | 0.2769 |
   | $3\cdot10^7$ | 9,258,472 | 8,210,826 | 0.2737 |

   Among these checkpoints the proportion is largest at $10^5$–$10^6$
   and decreases afterwards, slowly. The same holds for $E_0/X$
   ($0.312$ at $10^5$, $0.309$ at $3\cdot10^7$). At this height
   ($\log\log X\approx2.8$) the asymptotic saving is invisible, and the
   table proves nothing. The full log is
   [density/criterion_scan.log](density/criterion_scan.log). At
   $10^5$ the count 28,149 is the complement of the 71,851 starts
   with at least two full-rank matrices reported in
   [density_checks.log](density_checks.log). That script was written
   separately within this project, so the agreement is a consistency
   check, not an independent replication.

## 7. Credits and priority

The weighted count (Proposition 4.1), the charging to the position with
fewer small primes, and the average bound for $L(\sigma,\chi)$ come from
[JOINT_RANK.md](JOINT_RANK.md), prepared with ChatGPT at the request of
Luis Cebrian Fraile for this project. That note states
$O(X(\log\log X)^7/\sqrt{\log X})$. It had not been independently checked
or submitted. The present note is a complete rewrite of that proof. It
proves Størmer's theorem for non-squarefree $D$ (Lemma 1.0), the
weighted sieve with explicit parameters (Lemma 2.1), an explicit
Kronecker-symbol bound (Lemma 2.2), and full details of the
second-moment bound for $L$-values (Lemma 2.4). The reduction from a partner to two failing tests (Section 1) is
sketched in JOINT_RANK.md, which cites PAIRWISE_SUPPORT_RANK.md for
Størmer. The separate count of special witnesses (Lemma 4.2) and the
second-moment argument (Lemma 2.4) are also there; here they are
rewritten with explicit parameters. Mertens' theorems, Chebyshev's bound, Pólya–Vinogradov and
the structure of Pell solutions are cited. Størmer's theorem and its
use for equal squareclasses are classical; see
[PAIRWISE_SUPPORT_RANK.md](PAIRWISE_SUPPORT_RANK.md).

**Related literature.**
[N. Lebowitz-Lockard, *On pairs of consecutive sequences with the same radicals*, arXiv:2507.09899](https://arxiv.org/abs/2507.09899)
states unconditionally (Theorem 6, proved as Theorem 9 there) that the
number of pairs $m<n\le Y$ with $\mathrm{rad}(m+i)=\mathrm{rad}(n+i)$
for $0\le i\le k-1$ is at most $Y^{1/k}\exp((C_k+o(1))\log Y/\log\log Y)$.
Its Theorem 2 rules out #850 pairs altogether under a strengthened
abc-type conjecture (its Conjecture 1). We have not checked that
paper's proofs. That paper also cites the earlier work of Langevin
(abc implies finitely many partners), and of Balasubramanian–Shorey–Waldschmidt
and Shorey–Tijdeman on the length of blocks with equal radicals. For $k=3$ and $Y=X^{3-\eta}$, its Theorem 6 already
gives the following: the number of $x\le X$ having a partner
$y\le X^{3-\eta}$ is $\ll X^{1-\eta/3+o(1)}$. For each fixed $\eta>0$
this is a power saving. Taking $\eta=\eta(X)$ with $\eta\log\log X\to\infty$ covers partners up
to height $X^{3-o(1)}$, far beyond $X$, still with a saving better than
any power of $\log X$.
The new content of Theorem 1 is therefore the starts whose partners
all exceed $X^{3-o(1)}$, together with the fact that the test $E_i$,
which involves no partner at all, has density zero. Its saving is a
power of $\log X$ only. We found no one-sided statement of this kind in the
literature or in the repositories surveyed in
[RELATED_WORK.md](RELATED_WORK.md). Absolute priority is not claimed.

Directed by Mateo Cebrián Fraile. Proof written and checked with Claude
(Anthropic). Adversarial review of version 2 is recorded in the
RESEARCH.md section "Density theorem, version 2". No human peer review.
