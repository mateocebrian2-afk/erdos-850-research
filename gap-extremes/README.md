# Erdős #850 | Ten changes for fourth powers and twelve for sixth powers

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Statement

Let $M>N\ge3$ be integers. For $h=-1,0,1$ put $X_h=N+h$, $Y_h=M+h$ and suppose they have the same prime divisors at each shift. Choose consecutive shifts $i<j$ and let $k$ be the remaining endpoint. Define

$$
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_iF_j.
$$

A prime changes if $r=\nu_p(X_h)$ and $w_p=\nu_p(Y_h)$ differ at some shift. Count such a prime only once. Suppose $Y_k/X_k=(b/a)^q$ in lowest terms, $1\le a<b$. Thus $n=X_k=g a^q$, $m=Y_k=g b^q$, where $g=g_k$.

**Proposed theorem.** Each row applies under $Z\le M^{1/H}$, with no minimum height assumption. At **each** of $i,j$, each indicated factor of $b^q-a^q$ supplies a disjoint group of primes with $3r/2<w_p<5r/2$ and lower product $\prod p^r>M^\gamma$.

| $q$ | $H$ | Factors used at each shift | $\gamma$ | Distinct changing primes, at least |
|---:|---:|---|---:|---:|
| 3 | 100 | $b-a,\ b^2+ab+a^2$ | $1/128$ | 8 |
| 4 | 100 | $b-a,\ b+a,\ b^2+a^2$ | $1/128$ | **10** |
| 5 | 160 | $b-a,\ (b^5-a^5)/(b-a)$ | $1/512$ | 8 |
| 6 | 300 | $b-a,\ b+a,\ b^2+ab+a^2,\ b^2-ab+a^2$ | $1/512$ | **12** |

In particular, at $Z\le M^{1/100}$, if the ratio at $k$ is a square and there are eight or nine changing primes, **some change at $k$ is 2 modulo 4**. Indeed, otherwise the ratio would be a fourth power. At $Z\le M^{1/300}$ and with at most eleven changing primes, a square at $k$ must also have some change indivisible by 3. The two witnesses may differ.

[PR 112](https://github.com/mateocebrian2-afk/erdos-850-research/blob/0ec042293a69c1ba4372cc3a99987860863cf141/gap-signs/README.md) gives eight for squares and an [asymptotic split for fixed powers](https://github.com/mateocebrian2-afk/erdos-850-research/blob/0ec042293a69c1ba4372cc3a99987860863cf141/gap-signs/POWERS.md) when $\log Z=o(\log M)$. Here the exponents $1/H$ are fixed positive constants. [The companion note](PAIRS.md) treats the square itself, and arbitrary ratios, under a different restriction on $Z$. Neither note settles the general existence problem.

## 2. Inputs and constants

Put $\Delta=M-N$, $t_h=h-k$, $c_h=g_h/\gcd(g_h,Y_h/g_h)$ and $d=\Delta/(g_i g_j)$. Use §§2, 5 and 6 of PR 112. In particular

$$
\begin{gathered}
d\in\mathbb Z_{>0},\quad g\mid 2d,\qquad c_hY_h=F_hg_h^2,\qquad
W=d^2c_ic_j=Z\Delta^2/(Y_iY_j)< Z,\\
g\le2\sqrt Z,\quad \sqrt{M/(2Z)}\le g_h\le\sqrt{2MZ}\quad(h=i,j).
\end{gathered}
$$

There are four distinct primes witnessing falls $r>40w_p$ at $i,j$ and both $r>100w_p$ and $w_p>100r$ at $k$. The former two divide $c_i,c_j$, respectively, the latter two divide $g$. Thus $g\ge6$, $d\ge3$, $2\le c_h\le Z/18$, and
$$
4Z>4W\ge c_i c_j g^2\ge 2^2 3^2\cdot5\cdot7=1260,\qquad M\ge Z^H>2^{8H}.
$$
The weighted minimum uses the smallest primes for the squared factors.

For any divisor $C$ of $b^q-a^q$ write $G_h(C)=\gcd(g_h,C)$. Then
$$
G_i(C)G_j(C)\ge C/d \tag{1}
$$
because $C\mid d g_i g_j$ and $\gcd(g_i,g_j)=1$. At each $h=i,j$ the entire contribution to $g_h$ from primes outside $3r/2<w_p<5r/2$ is at most $(F_h c_h)^2$. Indeed $\nu_p(F_h)=(w_p-2r)_+$ and $\nu_p(c_h)=(2\min(r,w_p)-w_p)_+$. For a divisor $G_h(C)$ the same bound applies to the part removed. For retained primes the exponent in $g_h$ is $r$.

## 3. A cubic approximation for the linear factors

Take $C=b-a$, or $C=b+a$ when $q$ is even. Set $w=C/b$ and $v=1-(1-w)^q=\Delta/m$. Fix $h=i$ or $j$ and denote the other shift in the pair by $h'$. Define
$$
s_i=-t_i,\quad s_j=t_j,\quad D=s_h F_{h'},\quad
u=\frac{d c_{h'} g_h}{Dg_{h'}},\quad \kappa=-2Z/W.
$$
Since $m=t_jY_i-t_iY_j$ and $t_i t_j=2$, we have
$$
u=v(1+\kappa u^2),\qquad
u^2=\frac{W}{Z}\frac{Y_h}{s_h^2Y_{h'}}<4. \tag{2}
$$

The following finite polynomial certificate is provided by [check.py](check.py), function `pade`. Work first with indeterminates $w,c$ and write $v=1-(1-w)^q$, $f=v+cv^3+2c^2v^5$. Form the three-by-four matrix
$$
E_{j,i}=[w^{j-i}]f,\qquad j=4,5,6,\quad i=0,1,2,3.
$$
Let $Q$ have coefficients $(-1)^i\det E_{\widehat i}$, deleting column $i$, and remove their common polynomial content in $\mathbb Z[c]$. Take $P$ to be the truncation of $Qf$ through degree three in $w$. The two polynomials have integer coefficients, degrees at most 3 in $w$ and 4 in $c$, and $w^7\mid Qf-P$. The following size and sign tests use only integer operations.

| $q$ | $A$ | $a_0$ | Minimum nonzero coefficient in (3) |
|---:|---:|---:|---:|
| 3 | 27 | 3 | 282429536481 |
| 4 | 32 | 3 | 140737488355328 |
| 5 | 33 | 4 | 2384185791015625 |
| 6 | 39 | 4 | 2369190669160808448 |

For $T=P,Q$ the sum of $|[w^i c^j]T|\,2^{i+j}$ is less than $2^A$. Put $R=(PQ-v(Q^2+cP^2))/w^7$. It is a polynomial and
$$
(1+t)^{q-1}R\left(\frac{2t}{1+t},-2-z\right) \tag{3}
$$
has nonnegative coefficients and strictly positive constant term. At the actual point take $t=w/(2-w)>0$ and $z=-2-\kappa>0$. Hence $uQ-P\ne0$ at $c=\kappa$, since $P=uQ$ would give $w^7R=0$ by (2). This also handles a putative common zero of $P,Q$.

## 4. Divisibility at every prime

Evaluate at $c=\kappa$ and put $G=G_h(C)$. The nonzero integer
$$
J=W^7D^4 g_{h'} b^3(uQ-P)
$$
is divisible by $G^7$. To see this, both $g_{h'}$ and $b$ are units at every prime of $G$. In $Qf-P$ all powers of $w$ have degree at least seven, and $W^7$ clears the powers of $\kappa$. For the remaining term use the exact identity
$$
u-f=\kappa^3 v^3 u^2(u^2+2uv+2v^2), \tag{4}
$$
obtained by substituting $u-v=\kappa vu^2$ successively. Every term on the right has degree seven in $v,u$ together. Locally $v$ and $Du$ are multiples of $G$, and $D^4$ covers every denominator in $u$. The additional factor $Q$ leaves $W^7$ sufficient. This argument permits primes dividing $D$, $W$ or $q$. Global integrality follows directly from the original expression for $J$.

Now $W^4|P|,W^4|Q|<2^A Z^4$, $|D|\le2Z$, $|u|<2$, $b^q=m/g<M$. Thus
$$
G^7\le |J|<2^{A+7} Z^{23/2} M^{1/2+3/q}. \tag{5}
$$
This upper bound on one share forces the other share to be large. Indeed
$$
\frac Cd\ge\frac{\Delta}{dq g b^{q-1}}
=\frac{\sqrt{Y_iY_j}\sqrt{c_i c_j}}{q\sqrt Z\,g^{1/q}m^{1-1/q}}
\ge\frac{M^{1/q}\sqrt{c_i c_j}}{2^{a_0} Z^{1/2+1/(2q)}}. \tag{6}
$$
Here $(M-1)/(M+1)>15/16$ and $q 2^{1/q}(16/15)\le2^{a_0}$.

## 5. Separate primes at each shift

For the linear factors, assign an odd prime dividing $b-a$ or $b+a$ to that factor first. For even $q$ assign 2 to the linear factor with greater valuation when present. The smaller valuation is at most one. Exclude 2 whenever it also changes at $k$. This costs at most a factor of two in any linear share after restricting to the near rises. Indeed if 2 is such a rise and changes at $k$, the two shifts are even endpoints and the upper valuation at $k$ is one. The lower valuation there exceeds one, so $r=1$ at $h$. If it is excluded for both reasons the loss is still at most two.

Let $L$ be the product of $p^r$ over retained primes at $h'$ for the chosen linear factor. By (1), (5) and (6),
$$
\begin{aligned}
L&\ge\frac{C/d}{2G_h(C)(F_{h'}c_{h'})^2}\\
&>2^{6-a_0-1-(A+7)/7}
 M^{(8-q)/(14q)} Z^{-(1/2+1/(2q)+23/14+7/2)} .
\end{aligned} \tag{7}
$$
Here $\sqrt{c_i c_j}/(F_{h'}c_{h'})^2\ge\sqrt2\,18^{3/2}Z^{-7/2}>2^6 Z^{-7/2}$. The excess over $M^\gamma$ follows by $Z\le M^{1/H}$ and $2<M^{1/(8H)}$. The four resulting lower exponents are $241/4200,13/1400,21/6400,121/50400$, respectively.

For the other factors use the following arguments.

* **Odd $q=3,5$.** Write $C_q=(b^q-a^q)/(b-a)$. Since $g_h\mid g(b-a)C_q$ with $\gcd(g_h,g)\le2$, we have $G_h(C_q)\ge g_h/(2(b-a))$. The gcd of the two factors divides $q$ and an odd common prime has valuation one in $C_q$ by the binomial expansion at $a=b$. Also $C_q$ is odd. The remaining near rises have lower product at least $\sqrt{M/(2Z)}/(2q M^{1/q} Z^4)>M^\gamma$.
* **Fourth powers.** For the square with roots $a^2,b^2$, the positive sign in PR 112, Theorem A, gives lower product $>M^{1/32}$ at $b^2+a^2$. No odd prime here divides either linear factor. If 2 divides $b^2+a^2$, both $a,b$ are odd and $\nu_2(b^2+a^2)=1<\nu_2(b^2-a^2)$, so 2 goes to the negative sign. If neither sign is even and 2 enters by a tie, its exponent in $g_h$ is at most one since $g_h\mid g(b^4-a^4)$ and $\gcd(g_h,g)\le2$. Thus after discarding 2 the positive group still gives more than $M^{1/32}/2>M^{1/128}$.
* **Sixth powers.** Write $b^3\pm a^3=(b\pm a)C_\pm$ with $C_\pm=b^2\mp ab+a^2$. By PR 112, (4), for the square with roots $a^3,b^3$, both $G_h(b^3\pm a^3)>M^{7/40}$. In detail, dividing that lower bound by $\log M$ gives at least $1/4-9/(8H)-2/(8H)-\sqrt{(1+1/(8H))(6/(8H)+2/H)/2}>7/40$. Hence $G_h(C_\pm)\ge M^{7/40}/G_h(b\pm a)$. The quadratics are odd and coprime to one another. Each meets a linear factor only possibly at 3, with valuation one in the quadratic. After removing 3 and the primes outside the window, (5) gives lower product greater than

$$
\frac{M^{7/40-1/7}}{3\cdot 2^{46/7}Z^{4+23/14}}>M^{1/512}.
$$

The near rises use disjoint primes between $i,j$, since these shifts are consecutive. The assignments exclude a collision with the two extreme changes at $k$. The separate falling primes at $i,j$ complete the count.

## 6. Reproduction

Run `python3 check.py` with SymPy in this directory and compare with [check.log](check.log). The polynomial computations in §3 are exact parts of the certificate. The 3,888 synthetic tests check (2) and the divisibility and nonvanishing of $J$ on tuples with prescribed power ratios. These examples need not have matching supports. The program also checks rational numerical inequalities in both notes. It does not verify the cited theorems or establish the existence of matching triples.
