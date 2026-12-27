# Interpolation at both neighboring positions

Use [the main hypotheses](README.md) and put $x=\log M$. We give the proof independently of PR 122, using the fixed-curve lemma of PR 120. The essential choice is to subtract a suitable power of one endpoint entry from the exponent vector of a power of the other. This keeps the contribution from $Q$ small over a long range of exponents.

## 1. Inputs and notation

By [PR 117 §§1–2](../gap-nine/README.md) and [PR 115, FIXED](../gap-escape/FIXED.md), eventually exactly one member $p$ of $S=\{2,3\}$ changes, the other member $u$ is the only unchanged prime, and the seven outside primes escape every fixed finite set. We assume $p$ is selected at $k$. By [PR 119, INPUTS §§1–2](../gap-indices/INPUTS.md), at $k$ one prime falls and one rises, each with a power of exponent difference exceeding $M^{.96}$. These are $p,Q$. Thus the shapes in §1 of the main note hold and $A-C$ and $B-E$ have opposite signs and are even.

At each $s=e,f$ there are exactly three primes outside $S$, one selected fall and two retained rises. For a prime at this position use $r,w$ for its lower and upper exponents. Each rising prime $q$ has $q^r>M^{.2},q^w>M^{.4}$. Put $n=g_k a_0^2,\ m=g_k b_0^2$ with $(a_0,b_0)=1$. One retained prime divides $b_0-a_0$ and the other divides $b_0+a_0$ by the opposite-sign assignment. In particular at $f$ the two values of $H/t$ modulo the respective primes are opposite signs, since $n/t\equiv k$ and $H/n=b_0/a_0$.

Recall the bounds of PR 119 for $c_s=g_s/\gcd(g_s,Y_s/g_s)$,
$$
g_k\le2\sqrt Z,\quad c_e c_f\le Z,\quad X_s\ge M/(4Z),\quad
\nu_q(F_s)=(w-2r)_+,\quad \nu_q(c_s)=(2\min(r,w)-w)_+ .
$$
We use two facts about $S$ in the neighboring positions.

* A power of the unchanged prime $u$ there has log $o(x)$ by [PR 117, SWITCH §1](../gap-nine/SWITCH.md), including 2 at even endpoints.
* An extra change at 2 is possible only when $p=2$, at $s=-k$. An extra fall has upper exponent one and lower power below $4Z$ by PR 119. An extra rise has lower exponent one and upper power with log at most $\log Q+o(x)$ by [PR 121 §§3–4, (5)](../gap-doubling/README.md). For upper exponent two the latter bound is immediate. That proof allows a common factor $3^G$ and does not use any exact doublings.

## 2. A local power obstruction

For a fixed prime $l$, let $0\le i,j,a,b<l$ be not all zero. Suppose on an unbounded sequence there is a positive rational root
$$
L^l=U^i T^j X_e^a Y_e^b,\qquad
U=n/t,\quad T=H/t,\quad t=|k-f| .
\tag{1}
$$
We prove that this is impossible if **either**

* $l$ is odd and $l\le97$, or
* $L\equiv\pm1$ at one retained rising prime of $f$ throughout the sequence, for arbitrary fixed $l$.

The denominator of $L$ divides $t^{i+j}$ and $\log L=O_l(x)$. At $f$ the constant term of the right side is a sign, since $U$ reduces to $k$, $T$ to a sign and both $X_e,Y_e$ to $\epsilon=e-f$. For odd $l$ the polynomial $R^l\mp1$ has a linear factor, so all its roots have degree at most $l-1$. In the second case the indicated branch has degree one. For $l=2$, $j$ odd gives a positive sign at one of the two rises, and $j$ even with $k^i\epsilon^{a+b}=1$ gives it at both. A positive sign forces $L\equiv\pm1$. This explains the square statement in the main note.

## 3. The monomials

Take a subsequence fixing all positions and roles. Call the endpoint entry with the large power of $p$ the integer $R$, and the other $W$, so $\{R,W\}=\{n,m\}$. Write
$$
R=p^r u^G Q^v,\qquad W=p^{r'}u^G Q^{v'},\qquad r>r',\quad 0<v<v'.
$$
Pass to limits
$$
u_0=\lim\log R/x,\quad v_0=\lim\log W/x,\quad
\beta=\lim v\log Q/x,\quad \gamma=\lim\log(p^{r'}u^G)/x,
\quad \eta=\lim\log(M/N)/x,\quad z=\lim\log Z/x .
$$
We have $u_0v_0=1-\eta$, $u_0,v_0\ge.99$, $0\le\eta\le z\le.01$ and $\beta,\gamma\le z/2$ by the bound on $g_k$. Define
$$
\lambda=\lim v/v'=\beta/(v_0-\gamma),\qquad
\mathcal D=(v_0-\gamma)(u_0-v_0\lambda)
=1-\eta-u_0\gamma-v_0\beta>0 .
$$
For fixed positive integers $I,B_0$ take the $N_0=2l I B_0$ functions
$$
R^h W^{j'-\lfloor hv/v'\rfloor} H^d L^w,
\qquad 0\le h<I,\quad 0\le j'< B_0,\quad d=0,1,\quad 0\le w<l. \tag{2}
$$
For each fixed dimension the floors range over a finite list. Fix that list on a subsequence. The factor before $H^d L^w$ evaluates to an integer since its $Q$-exponent is at least $j'v'$, $r>r'$ and the $u$-exponents of $R,W$ agree. A fixed power of 2 clears all remaining denominators.

For formal independence treat $n,m$ as indeterminates. The first quadratic extension $H^2=nm$ has field $\mathbb Q(n,H)$, $m=H^2/n$. In this field (1) is a product of powers of $n,H,n+e-k,(H^2+(e-k)n)/n$ times a constant. The distinct prime polynomials $n+e-k$ and $H^2+(e-k)n$ detect the last two exponents. If they vanish modulo $l$, the divisors $n,H$ detect the first two. Thus some valuation is prime to $l$, giving degree exactly $l$ on adjoining $L$ by the denominator of its extended valuation. This remains true over algebraically closed constants. Now (2) is independent by the two successive power bases and the distinct Laurent monomials for each pair $d,w$.

## 4. Local conditions

Label the six outside primes at $e,f$ by $q_i$, with exponents $r_i,w_i$. Take limits
$$
x_i=\lim r_i\log q_i/x,\qquad y_i=\lim w_i\log q_i/x .
$$
Work only with labels of positive product $x_i y_i$. For each fix a parameter $a_i>0$. At position $s$ use variables $X_s,Y_s$ at the origin. Both $n,m$ have nonzero constant $k-s$ and $H$ has either constant $\pm(k-s)$. Negative powers of $W$ have expansions at units. Fix the branch signs on a subsequence.

At $f$ one may expand $L$ as well, using a root of the constant equation in §2. For all sufficiently large $q_i$ the residual roots are simple, since $q_i$ escapes every fixed set. Lift the actual residue to the root of the constant equation in $\mathbb Q_{q_i}$. It specifies an embedding of the corresponding root field into that completion. The expansion on this branch converges at the given local values with integral coefficients by recursive division by the unit derivative. Its evaluation is the actual root by uniqueness in the residue class. There are finitely many choices of irreducible factor and signs. Conditions over the chosen number field are imposed over the rationals using a fixed basis. This procedure uses no moving coefficients in the Subspace Theorem.

At $e$ keep the coefficients of the powers $1,L,\ldots,L^{l-1}$ separate and impose the conditions on each. This always costs at most $l$ per coefficient and is valid since $L$ is integral at $q_i$. The same option is available at $f$.

Let $l\alpha_i$ be the allowed cost per coefficient. In the first case of §2 take $\alpha_i=(l-1)/l$ throughout $f$, and 1 at $e$. In the second case take $1/l$ at the specified rise and 1 elsewhere. In either case impose vanishing of every term of weight
$$
h x_i+j' y_i < a_i B_0
$$
in the two local variables with nonnegative integral degrees $h,j'$. By counting lattice points in each triangle the codimension is at most
$$
K=l\sum_i\alpha_i\left(\frac{a_i^2 B_0^2}{2x_i y_i}+O(B_0+1)\right).
$$
Choose a basis over the rationals with integral coefficients of the resulting space, of dimension $D_0\ge N_0-K$. After clearing the fixed denominators, divide the evaluation vector by
$$
D_*=\prod_i q_i^{m_i},\qquad
m_i=\min\{h r_i+j'w_i\mid h,j'\in\mathbb Z_{\ge0},\quad h x_i+j' y_i\ge a_iB_0\}.
$$
The vector is integral, and $\log D_*\ge(1-o(1)) B_0 x\sum_i a_i$ at fixed dimensions by comparison of each positive weight with its limit. This minimum avoids losses from rounding at a moving prime.

## 5. The product at the fixed places

At each of $\infty,2,3$ order (2) by decreasing local magnitude and row-reduce the basis in those columns. For fixed dimensions and choices this gives invertible rational changes of basis from a finite list. Each new coordinate before common scaling is bounded by the local magnitude of its pivot monomial times a fixed constant.

Before dropping any columns, the sum of log magnitudes over the three places, divided by $N_0 x$, is at most
$$
(v_0-\gamma)B_0/2+O_l(1)+o(1).
$$
Indeed the $Q$-exponent of the first factor in (2) is in $[j'v',(j'+1)v')$, and its product over the three places is precisely the corresponding $Q$-power. The bounded powers of $H,L$ cost $O_l(x)$ per column.

At infinity no column removal can increase the product for large heights. At each finite place at most $K$ columns are removed. Their combined loss over both places is at most
$$
K\big((u_0-v_0\lambda)I+O_l(B_0+1)+o(1)\big)x .
$$
For clarity, the slopes in $h$ of the two valuations, up to a rounding error of at most the respective valuation of $W$, are $r-(v/v')r'$ at $p$ and $(1-v/v')G$ at $u$. Both are nonnegative. Their sum weighted by the log primes and divided by $x$ tends to $u_0-\beta-\lambda\gamma=u_0-v_0\lambda$. Thus the estimate allows different omitted columns at the two places. The common division saves $D_0\log D_*$ since $D_*$ is prime to 6.

An upper bound strictly negative on the scale $x$ at any fixed dimensions with $D_0\ge2$ would contradict the [Subspace Theorem, Evertse, Theorem 1.1 with the number of forms equal to the dimension](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). Indeed the integer vector has norm $\le\exp(O_{I,B_0,l}(x))$, so a sufficiently small fixed positive exponent suffices. To use the primitive version, dividing by the gcd $d$ of the coordinates multiplies the product by $(d|d|_2|d|_3)^{-D_0}\le1$ and decreases the norm. The resulting finite union of proper rational subspaces would give a fixed nontrivial relation on an unbounded subsequence. Zero vectors also give such a relation. By formal independence the corresponding function is nonzero. Taking its norm over $\mathbb Q(n,m)$ and clearing denominators gives a fixed nonzero polynomial relation in $n,m$, excluded by [PR 120 §3](../gap-classes/README.md).

First take the height limit with all dimensions fixed. Then use $I=B_0^2$ and let $B_0$ grow. Since $D_0/N_0\to1$, the product bound divided by $N_0B_0x$ gives
$$
0\le \frac{v_0-\gamma}{2}+(u_0-v_0\lambda)\sum_i
\frac{\alpha_i a_i^2}{4 x_i y_i}-\sum_i a_i .
$$
Minimizing at $a_i=2x_i y_i/(\alpha_i(u_0-v_0\lambda))$ proves
$$
\boxed{4\sum_i x_i y_i/\alpha_i\le 2\mathcal D.} \tag{3}
$$
Labels omitted for zero product contribute zero.

## 6. The available margin

For one row $s=e,f$ write $x_1,y_1,x_2,y_2$ for the limits at its two rises, and $x_3,c$ at its fall. Use $z_s=\lim\log F_s/x$. Write $b_s,h_s$ for the limiting lower and upper log contributions divided by $x$ at a secondary change of 2 in this row, zero if absent. Put
$$
\delta_i=y_i-2x_i\ (i=1,2),\quad d_s=\sum_{i=1}^2(-\delta_i)_+,\quad
\Delta=x_1-x_2,\qquad W_s=4\sum_{i=1}^3 x_i y_i.
$$
Only in this section $c$ is the upper weight at a single prime. Over the two rows we have
$$
\sum z_s=z,\quad \sum(c+d_s)\le z,\quad
\sum b_s\le z,\quad \sum h_s\le\beta .
$$
The second bound follows from $c_ec_f\le Z$ in the original notation. The final bound uses §1, since an extra rise makes the large $p$-entry $R=n$ and $\log Q\le v\log Q$. There is at most one secondary change. As the unchanged prime contributes zero to these limits,
$$
x_1+x_2=(1-c-z_s+d_s)/2,\quad
\delta_1+\delta_2=z_s-h_s-d_s,\quad
x_3=1-\eta-b_s-x_1-x_2 .
$$
Direct expansion gives
$$
\begin{aligned}
W_s={}&1-z_s-h_s+3c^2+3cz_s+ch_s+z_sh_s-4c(\eta+b_s)\\
 &+d_s(1-3c-h_s)+4(\Delta+(\delta_1-\delta_2)/4)^2
 -(\delta_1-\delta_2)^2/4 .
\end{aligned}
$$
Here $|\delta_1-\delta_2|\le z_s-h_s+d_s\le z_s+d_s$. The positive linear term in $d_s$ absorbs $(2z_sd_s+d_s^2)/4$ since $c,h_s,z_s,d_s\le.01$. Using $3c^2-4cb_s\ge-4b_s^2/3$ gives
$$
W_s\ge1-z_s-h_s-z_s^2/4-4c\eta-4b_s^2/3>.984 .
$$
In the last comparison $h_s\le\beta\le.005$. Summing and using $\mathcal D\le1-\eta-.99\beta$ yields
$$
2\mathcal D-W_e-W_f\le
z+\tfrac{19}{12}z^2-(2-4z)\eta-.98\beta
\le .01+\tfrac{19}{120000}. \tag{4}
$$
For odd $l\le97$, (3) needs at least $W_f/(l-1)>.984/96=.01025$ on the left of (4), impossible. A single rational branch in §2 instead requires at least $4(l-1)x_i y_i\ge .32$ there by the rise bounds in §1. This is also impossible. This completes the local power obstruction.

### A shorter route to the parity and exact order results

For the single rational branch argument alone one can bypass PR 121 §4. Use only $\sum h_s\le z$ from the definition of $F_s$ and the lower exponent one of the extra rise. The same row computation then gives
$$
2\mathcal D-W_e-W_f\le 2z+\tfrac{19}{12}z^2<.021<.32 .
$$
Thus neither the parity exclusion nor equality of the group orders depends on the sharper asymptotic estimate for the secondary power of 2. That estimate is used in the small odd prime cutoff of 97.
