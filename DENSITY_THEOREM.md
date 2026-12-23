# Almost every positive integer has no Erdős #850 partner

23 December 2026 · Erdős problem #850 · Proposed theorem for review

For a positive integer $n$ write $P(n)$ for its set of prime divisors.
Call positive integers $x\neq y$ **partners** if

$$
P(x)=P(y),\qquad P(x+1)=P(y+1),\qquad P(x+2)=P(y+2).
$$

Problem #850 asks whether partners exist. Put

$$
N(X)=\#\{1\le x\le X:\ x \text{ has a partner } y \text{ of any size}\}.
$$

**Theorem 1.** For every $\varepsilon>0$,

$$
N(X)\ll_\varepsilon \frac{X}{(\log X)^{\delta-\varepsilon}},\qquad
\delta=\frac{3-2\sqrt2}{7-2\sqrt2}=0.04112\ldots
$$

In particular $N(X)\ll X/(\log X)^{1/25}$, and the set of integers
having a partner has natural density zero. Equivalently, for almost
every $x$ the ordered triple $(P(x),P(x+1),P(x+2))$ determines $x$
among all positive integers.

The partner is not bounded in terms of $X$: it may be smaller or larger
than $x$ and of arbitrary height. The proof is unconditional and uses
Størmer's theorem on Pell equations, quadratic reciprocity in the form
of the Kronecker symbol, Mertens' theorems and Brun's pure sieve. It
does not assume an abc estimate. It does not show that the exceptional
set is empty, and the implied constants give no useful finite cutoff.

Theorem 1 follows from a statement about a test that depends on $x$
alone (Theorem 2 below): the test fails on a set of density zero, and
a start with a partner must fail it twice.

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

**Theorem 2.** For each $i\in\{0,1,2\}$ and every $\varepsilon>0$,

$$
\#\{1\le x\le X: E_i(x)\}\ll_\varepsilon X(\log X)^{-\delta+\varepsilon}.
$$

By Corollary 1.3, $N(X)\le\#E_0+\#E_1$, so Theorem 2 implies
Theorem 1. The rest of this note proves Theorem 2 for a fixed $i$.
Write $n=n_i$, which runs through $[1,X+2]$, $H=H_i=\{h_1,h_2\}$,
$L=\log X$ and $\mathcal L=\log L$.

## 2. Tools

All primes $q$ below are odd. Constants are absolute unless indicated.

**(M) Mertens.** $\sum_{p\le z}1/p=\log\log z+O(1)$,
$\sum_{p\le z}(\log p)/p=\log z+O(1)$, and
$\prod_{3\le q\le z}(1-2/q)\asymp(\log z)^{-2}$ for $z\ge3$. Also
$\theta(t)=\sum_{p\le t}\log p\le2t$.

**Lemma 2.1 (pure sieve).** There is $z_0$ such that the following
holds for $z\ge z_0$. For each odd prime $q\le z$ let
$\Omega_q\subset\mathbb Z/q$ have $\nu_q\le2$ elements (possibly
none). Let $I$ be a half-open real interval of length
$Y\ge\exp(15\log z\,\log\log z)$. Then

$$
\#\{t\in I\cap\mathbb Z:\ t\bmod q\notin\Omega_q\ \forall q\le z\}
\le C\,Y\prod_{q\le z}\Bigl(1-\frac{\nu_q}{q}\Bigr).
$$

*Proof.* Let $J$ be the even integer $2\lceil6\log\log z+6\rceil$.
For a set $T$ of primes write $N_T$ for the number of $t\in I$ lying in
$\Omega_q$ for all $q\in T$. By the Chinese remainder theorem
$N_T=Y\prod_{q\in T}\nu_q/q+\theta_T\prod_{q\in T}\nu_q$ with
$|\theta_T|\le1$. Inclusion–exclusion truncated at the even depth $J$
(Bonferroni) bounds the count above by
$\sum_{j\le J}(-1)^j\sum_{|T|=j}N_T$. With $\rho_q=\nu_q/q$ and
$s=\sum_q\rho_q\le2\log\log z+2$, this is at most

$$
Y\prod_q(1-\rho_q)+Y\sum_{j>J}\frac{s^j}{j!}+\Bigl(1+\sum_q\nu_q\Bigr)^J.
$$

Since $J\ge2es$, the middle sum is at most
$2(es/J)^J\le2^{1-J}\le2(\log z)^{-8}$. The last term is at most
$(2z)^J\le\exp\bigl((12\log\log z+14)(\log z+1)\bigr)\le Y(\log z)^{-3}$
for $z\ge z_0$. Both are $O(Y(\log z)^{-2})$, which is
$O(Y\prod_q(1-\rho_q))$ because
$\prod_q(1-\rho_q)\ge\prod_{3\le q\le z}(1-2/q)\gg(\log z)^{-2}$. $\square$

The lemma applies to any arithmetic progression after a linear change
of variable, provided the classes are transported to the new variable,
which is possible at primes not dividing the step.

**Lemma 2.2 (character sums).** Let $A$ be a nonzero integer that is
not a square, and $z\ge2$. Then

$$
\sum_{\substack{q\le z\\ q\nmid A}}\frac{(A/q)}{q}\le\log\log(16|A|)+C.
$$

*Proof.* Let $\chi=(4A/\cdot)$ be the Kronecker symbol. Because
$4A\equiv0\pmod4$ is not a square, $\chi$ is a real nonprincipal
Dirichlet character modulo $k=4|A|\ge8$, with $\chi(2)=0$ and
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

**Corollary 2.3.** For $A$ as above and $z\ge3$,

$$
\sum_{\substack{q\le z\\ (A/q)=-1}}\frac1q\ \ge\
\frac12\Bigl(\log\log z-\log\log(16|A|)-\log\log\log(16|A|)\Bigr)-C.
$$

*Proof.* The left side is
$\frac12\bigl(\sum_{3\le q\le z,\,q\nmid A}1/q-\sum_{q\le z,\,q\nmid A}(A/q)/q\bigr)$.
Use (M), Lemma 2.2, and
$\sum_{q\mid A}1/q\le\sum_{j\le r}1/p_j\le\log\log(r+2)+O(1)$, where
$r\le\log_2|A|$ is the number of prime factors of $A$. $\square$

## 3. Reduction to a small cofactor

**Lemma 3.1.** Suppose $E_i(x)$ holds. Then there exist $m\mid n$ with
$1\le m\le\sqrt n$ and a case $c\in\{1,2\}$ with the following
property. Put $A_h=m$ in case 1 and $A_h=hm$ in case 2. Then for each
$h\in H$ and each odd prime $q\mid n-h$ we have $q\nmid A_h$ and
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

Fix $0<a<1/2$, to be chosen in Section 6, and split according to
whether $m\le\exp(L^a)$. Throughout Sections 4 and 5 we assume
$X\ge X_0(a)$ is large enough for the finitely many explicit
inequalities used, for example $z\ge z_0$ in Lemma 2.1 and
$(e/5)(1+1/\log W)<0.6$ below. These hold for large $X$ because every
scale used is at least $L^a$. Since $m\le\sqrt{X+2}$, the second range is
$\exp(L^a)<m\le\sqrt{X+2}$.

## 4. Small cofactors: $m\le\exp(L^a)$

Let $z_1=\exp(L/(100\mathcal L))$. Fix $m$ and a case. Write
$n=m\ell$ with $1\le\ell\le(X+2)/m$. For each odd prime $q\le z_1$ let
$\Omega_q$ be the set of classes $\ell\bmod q$ with $m\ell\equiv h$ for
some $h\in H$ with $(A_h/q)=-1$. Such $q$ do not divide $m$, so each
such $h$ gives exactly one class; the classes for $h_1\ne h_2$ are
distinct because $q\nmid h_1-h_2$. By Lemma 3.1, $\ell$ avoids
$\Omega_q$ for all these $q$. The interval has length at least
$X^{1-o(1)}\ge\exp(0.15L)\ge\exp(15\log z_1\log\log z_1)$. Lemma 2.1
gives at most

$$
C\frac{X}{m}\exp\Bigl(-\sum_{h\in H}\ \sum_{q\le z_1,\ (A_h/q)=-1}\frac1q\Bigr)
$$

values of $\ell$. Since $|A_h|\le2\exp(L^a)$ and
$\log\log z_1=\mathcal L-O(\log\mathcal L)$, Corollary 2.3 gives
$\sum_{q\le z_1,(A_h/q)=-1}1/q\ge\frac{1-a}2\mathcal L-O(\log\mathcal L)$
for every nonsquare $A_h$.

* If both $A_h$ are nonsquares, the count is $\ll(X/m)L^{-(1-a)+o(1)}$.
  Summing over $m\le\exp(L^a)$ and both cases costs a factor
  $O(L^a)$. Total: $X L^{2a-1+o(1)}$.
* Otherwise $m$ is a square or twice a square, by Lemma 3.1. The count is
  $\ll(X/m)L^{-(1-a)/2+o(1)}$, and $\sum 1/m$ over such $m$ is
  $O(1)$. Total: $X L^{-(1-a)/2+o(1)}$.

## 5. Large cofactors: $\exp(L^a)<m\le\sqrt{X+2}$

Cover this range by the blocks $W<\log m\le2W$ with $W=W_j=2^jL^a$,
$j\ge0$, intersected with $m\le\sqrt{X+2}$. There are $O(\log L)$
blocks and $L^a\le W\le L/2+1$. Fix a block, and let

$$
z=z_W=\exp\Bigl(\frac{W}{100\log W}\Bigr),\qquad k_0=\lceil10\log W\rceil.
$$

For $n\le X+2$ let $S(n)$ be the set of odd primes $q\le z$ dividing
$(n-h_1)(n-h_2)$. Each such $q$ divides exactly one of the two factors,
called its type $h_q\in H$. The pair $\sigma=(S,(h_q))$ is the *profile*
of $n$. Write $k=|S|$ and $D=\prod_{q\in S}q$.

**Many small prime rows.** The number of $n\le X+2$ with $k\ge k_0$ is
at most the sum, over sets $T$ of $k_0$ odd primes $\le z$ and types,
of $(X+2)/\prod T+1$. This is at most

$$
(X+2)\frac{(2\log\log z+2)^{k_0}}{k_0!}+(2z)^{k_0}
\le(X+2)\Bigl(\frac{e(2\log W+2)}{10\log W}\Bigr)^{k_0}+e^{W/9}
\ll X W^{-5},
$$

since $(e/5)(1+1/\log W)<0.6$, $0.6^{10\log W}=W^{10\log0.6}<W^{-5}$ and
$e^{W/9}\le X^{1/9}$.

**Profiles with $k<k_0$.** Then $D\le z^{k_0}\le e^{W/9}$. Also
$\sum_{q\mid D}1/q\le\log\log(k_0+2)+O(1)$, so
$\prod_{q\mid D}(1-2/q)^{-1}\le\exp(6\sum_{q\mid D}1/q)=W^{o(1)}$,
using $-\log(1-u)\le3u$ for $0\le u\le2/3$. Let $F_\sigma$ be the set
of $n\le X+2$ with profile $\sigma$ for which $E_i$ holds with some
$m$ of Lemma 3.1 in the block. We bound $\#F_\sigma$ in two ways.

*(A) Count starts.* Profile $\sigma$ fixes $n\bmod D$ by the
Chinese remainder theorem. For odd $q\le z$ with $q\nmid D$, it forbids
the two classes $n\equiv h_1,h_2\pmod q$. Write $n=Dt+r$. The variable
$t$ ranges over an interval of length $\ge(X+2)/D\ge e^{0.8L}$. Lemma 2.1
and (M) give

$$
\#F_\sigma\le A_\sigma:=C\frac XD\prod_{\substack{3\le q\le z\\q\nmid D}}\Bigl(1-\frac2q\Bigr)
\le\frac XD\,W^{-2+o(1)}.
$$

*(B) Count factorizations.* If $n\in F_\sigma$ with cofactor $m$ in the
block, then $\gcd(m,D)=1$, and Lemma 3.1 at the primes of $S$ gives
$(A_{h_q}/q)=1$ for $q\in S$. For each case $c$, the residues
$m\bmod D$ coprime to $D$ satisfying these $k$ conditions number exactly
$\prod_{q\in S}(q-1)/2\le2^{-k}D$. Fix such an $m$ and write $n=m\ell$.
Then $\ell$ is fixed modulo $D$, and for odd $q\le z$ with
$q\nmid Dm$ it avoids two classes. The progression has length at least
$\sqrt{X+2}/D\ge e^{W-1-W/9}\ge\exp(15\log z\log\log z)$. Lemma 2.1 gives
at most $C\frac{X}{mD}\prod_{3\le q\le z,\,q\nmid Dm}(1-2/q)$ values of
$\ell$. The product is $W^{-2+o(1)}$ uniformly, because
$\sum_{q\mid m}1/q\le\log\log(3W)+O(1)$ for $m\le e^{2W}$ gives
$\prod_{q\mid m}(1-2/q)^{-1}=W^{o(1)}$. In one residue class $b\bmod D$,

$$
\sum_{\substack{e^W<m\le e^{2W}\\ m\equiv b\ (D)}}\frac1m\le e^{-W}+\frac WD.
$$

Summing over the at most $2\cdot2^{-k}D$ admissible classes (both
cases) and using $D\le e^{W/9}$, which makes $De^{-W}\le1\le W$, gives

$$
\#F_\sigma\le B_\sigma:=\frac XD\,W^{-2+o(1)}\cdot W\,2^{-k}.
$$

*Combination.* Hence
$\#F_\sigma\le\min(A_\sigma,B_\sigma)\le\sqrt{A_\sigma B_\sigma}
=\frac XD W^{-3/2+o(1)}2^{-k/2}$. Summing over all profiles, with
$\sum_{\sigma:\,|S|=k}1/D\le(\sum_{3\le q\le z}2/q)^k/k!$,

$$
\sum_{\sigma}\frac{2^{-k/2}}D\le\exp\Bigl(\sqrt2\sum_{3\le q\le z}\frac1q\Bigr)
\ll(\log z)^{\sqrt2}\le W^{\sqrt2}.
$$

The block therefore contributes at most

$$
XW^{-5}+X\,W^{\sqrt2-3/2+o(1)}.
$$

The $o(1)$ terms depend only on $W$ and tend to $0$ as $W\to\infty$.
Since $\beta:=3/2-\sqrt2=0.0857\ldots>0$ and $W_j=2^jL^a$, summing the
geometric series over the blocks gives
$X L^{-a\beta+o(1)}+XL^{-5a}$ for the large range.

## 6. Choice of $a$

Sections 4 and 5 give, for every $\varepsilon>0$,

$$
\#\{x\le X:E_i(x)\}\ll_\varepsilon X\bigl(L^{2a-1}+L^{-(1-a)/2}+L^{-a\beta}+L^{-5a}\bigr)L^{\varepsilon}.
$$

Choose $a=1/(2+\beta)=2/(7-2\sqrt2)=0.4794\ldots$. Then
$1-2a=a\beta=\delta$, while $(1-a)/2=0.26\ldots$ and $5a=2.39\ldots$
are larger. This proves Theorem 2, and hence Theorem 1.
Numerically $\delta=0.041129\ldots>1/25$. $\square$

## 7. Remarks, scope and numerics

1. **What is proved.** The exceptional set of $x$ (with a partner of
   any size) has density zero, with a logarithmic saving. Theorem 2 is
   stronger: it concerns the test $E_i$, which depends on $x$ only.
   Nothing here excludes an infinite exceptional set, and the problem
   remains open.
2. **Where the exponent is lost.** Section 4 is limited by the
   harmonic sum over $m$. Section 5 is limited by the factor $W$
   from $\sum1/m$ in a block against the saving $2^{-k/2}$, which leaves
   only $W^{\sqrt2-3/2}$. Replacing $\sqrt{AB}$ by $A^{1-\theta}B^{\theta}$
   with the optimal $\theta=1-\log_2(1/\ln2)$ improves $\beta$ to
   $1+\log_2(1/\ln2)-1/\ln2=0.08607$ and $\delta$ to $0.04126$. The
   theorem keeps the simpler value. Corollary 1.3 says *two* positions fail, and
   that second failure is not used. The project note
   [SHARP_RANK.md](SHARP_RANK.md) proposes the sharp exponent
   $3-\sqrt6$ for the two-failure test. That argument is longer, has
   not been independently checked, and is not used here.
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
   ($0.312$ at $10^5$, $0.309$ at $3\cdot10^7$). This is consistent
   with a saving of a small power of $\log X$ but proves nothing; at
   this height $\log\log X\approx2.8$. The full log is
   [density/criterion_scan.log](density/criterion_scan.log). At
   $10^5$ the count 28,149 is the complement of the 71,851 starts
   with at least two full-rank matrices reported in
   [density_checks.log](density_checks.log). That script was written
   separately within this project, so the agreement is a consistency
   check, not an independent replication.

## 8. Credits and priority

The method follows [DENSITY_RANK.md](DENSITY_RANK.md), prepared with
ChatGPT at the request of Luis Cebrian Fraile for this project. That
note states the exponent $1/25$ for each individual matrix, using the
same two-range argument and the same geometric-mean step. The present
note is a rewrite. It gives complete proofs of each non-standard
input (Mertens' theorems, Chebyshev's bound and the structure of Pell
solutions are cited): Størmer's theorem for non-squarefree
$D$ (Lemma 1.0), the pure sieve (Lemma 2.1), an explicit
Kronecker-symbol bound valid for every $z$ (Lemma 2.2), and the profile
decomposition with explicit parameters. It also optimizes the split
point, which gives $\delta=(3-2\sqrt2)/(7-2\sqrt2)$. Størmer's theorem
and its use for equal squareclasses are classical; see
[PAIRWISE_SUPPORT_RANK.md](PAIRWISE_SUPPORT_RANK.md).

**Related literature.**
[N. Lebowitz-Lockard, *On pairs of consecutive sequences with the same radicals*, arXiv:2507.09899](https://arxiv.org/abs/2507.09899)
states unconditionally (Theorem 6, proved as Theorem 9 there) that the
number of pairs $m<n\le Y$ with $\mathrm{rad}(m+i)=\mathrm{rad}(n+i)$
for $0\le i\le k-1$ is at most $Y^{1/k}\exp((C_k+o(1))\log Y/\log\log Y)$.
Its Theorem 2 rules out #850 pairs altogether under a strengthened
abc-type conjecture (its Conjecture 1). We have not checked that
paper's proofs. For $k=3$ and $Y=X^{3-\eta}$, its Theorem 6 already
gives the following: the number of $x\le X$ having a partner
$y\le X^{3-\eta}$ is $\ll X^{1-\eta/3+o(1)}$. For each fixed $\eta>0$
this is a power saving. Letting $\eta\to0$ slowly covers partners up
to height $X^{3-o(1)}$, far beyond $X$, still with a saving better than
any power of $\log X$.
The new content of Theorem 1 is therefore the starts whose partners
all exceed $X^{3-o(1)}$, together with the fact that the test $E_i$,
which involves no partner at all, has density zero. Its saving is
only logarithmic. We found no one-sided statement of this kind in the
literature or in the repositories surveyed in
[RELATED_WORK.md](RELATED_WORK.md). Absolute priority is not claimed.

Directed by Mateo Cebrián Fraile. Proof rewritten and checked with Claude
(Anthropic); adversarial review by a separate Claude subagent (three
rounds), recorded in the RESEARCH.md section "Density theorem". No
human peer review.
